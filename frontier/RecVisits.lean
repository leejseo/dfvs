import RecContinue

/-! # Nested executions with a single restoration site

Every ordinary transition belongs to a genuine standard WordRAM run.
A restoration visit records the exact input, output and a proof for
that call. Only register 41 is replaced on the caller's return path.
-/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Arg Segment At Fixed)
open Slots (Words width BankAt GraphAt Space WritesIn Keep stride Reply)
open LinkFlow (Keeps)
open Indexed (Mask Division)
open Indexed.RecControl (Answer)
open Induce (childKey)

variable {Q : Program .standard 48} {pc w a b u t q j f k : ℕ} {worker : Segment 48}
  {y z : Data 48} {i r : Fin 48} {V : Type} {key : V → ℕ} {d : Indexed.Data V}
  {x : Answer V} {p : Division V}

open Indexed (oracleFree)
open Induce (Mem Marks)

def response (y : Data 48) (N : Mem) (x : Answer V) : Data 48 :=
  ⟨(y.set 41 x.isSome.toNat).regs,N⟩

variable {root : ℕ}

inductive Visits (q root : ℕ) (Q : Program .standard 48) (pc : ℕ)
    (worker : Segment 48) : State 48 → State 48 → ℕ → Prop where
  | boot {s t n} (offset : pc = 267) (go : Runs (width q+2) Q s t n) :
      Visits q root Q pc worker s t n
  | code {s t n} (go : Runs (width q) Q s t n) : Visits q root Q pc worker s t n
  | call {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {d : Indexed.Data V}
      {j f k : ℕ} {y : Data 48} {N : Mem} {W : Mask V}
      (limit : k ≤ root) (site : At Q (pc+8600) (worker.code (pc+8600)))
      (s : Entry q j f k key d y) (a : Marks y.mem key W (7*q) (8*q))
      (ex : Budgets.Execution q y.mem N key d W k)
      (words : Words (width q) N) (keep : Keep y.mem N (stride q) (42*(q*q)))
      (result : Reply N key (d.restore oracleFree W k).val (7*q)) :
      Visits q root Q pc worker ⟨pc+8600,y⟩
        ⟨pc+8600+worker.size,response y N (d.restore oracleFree W k).val⟩
        (Budgets.charge d W k)
  | seq {s v t n m} (a : Visits q root Q pc worker s v n)
      (b : Visits q root Q pc worker v t m) : Visits q root Q pc worker s t (n+m)

theorem Visits.bounded {s t : State 48} {n : ℕ} (h : Visits q root Q pc worker s t n)
    (hp : ¬Q.ReadsWidth) (b : s.data.Bounded (width q+2)) : t.data.Bounded (width q+2) := by
  induction h with
  | boot _ go => exact go.bounded b
  | code go => exact (Runs.mono_width hp go (Nat.le_add_right _ 2)).bounded b
  | call _ _ _ _ ex words _ _ =>
    refine ⟨?_,fun i => (words i).mono (Nat.le_add_right _ _)⟩
    intro i
    by_cases hi : i = 41
    · subst i
      simp only [response,Data.set,Function.update_self]
      have := ex.positive
      apply ((Pivot.room ex.positive).mono (Nat.le_add_right _ 2)).of_le
      cases Option.isSome _ <;> simp; omega
    simp only [response,Data.set,Function.update_of_ne hi]
    exact b.1 i
  | seq a c ha hc => exact hc (ha b)

theorem ordinary {s t : State 48} {n : ℕ} (_hp : ¬Q.ReadsWidth)
    (h : Runs (width q) Q s t n) : Visits q root Q pc worker s t n :=
  .code h

variable [Fintype V] [DecidableEq V]

theorem service (h : Sites Q pc worker) (hp : ¬Q.ReadsWidth)
    (limit : k ≤ root) (c : Context q j f k key d p) (s : Entry q j f k key d y)
    {W : Mask V} (a : Marks y.mem key W (7*q) (8*q)) :
    ∃ z, Visits q root Q pc worker ⟨pc+8600,y⟩ ⟨pc+8109,z⟩ (Budgets.charge d W k+1) ∧
      Returned q j f key (d.restore oracleFree W k).val z ∧ Keep y.mem z.mem (stride q) j := by
  obtain ⟨N,ex,hw,hk,hr⟩ := Budgets.execute c.valid c.small c.limit c.names s.words s.graph a
  have call := Visits.call limit h.call s a ex hw hk hr
  exact ⟨_,call.seq (ordinary hp (.single (jmp h.resume.single))),
    ⟨⟨s.volume,s.start,s.fuel,s.bits,s.high⟩,hw,rfl,hr⟩,
    hk.sub le_rfl (by have := c.max; omega)⟩

variable {l : Answer ↥(Indexed.read p.A)} {r' : Answer ↥(Indexed.read p.B)}

set_option maxHeartbeats 1300000 in
theorem dispatch (h : Sites Q pc worker) (hp : ¬Q.ReadsWidth)
    (limit : k ≤ root) (c : Context q j f k key d p) (s : Frame y d q j f k p)
    (hw : Words (width q) y.mem) (g : Joined q j k key d p l y.mem)
    (ans : Reply y.mem (childKey key p.B) r' (7*q))
    (e : y.regs 42 = 1+l.isSome.toNat) (flag : y.regs 41 = r'.isSome.toNat)
    (na : y.regs 38 = (d.induce p.A).val.vs.length)
    (nb : y.regs 39 = (d.induce p.B).val.vs.length) (one : y.regs 1 = 1) :
    let x := d.join oracleFree k p l r'
    ∃ z t, Visits q root Q pc worker ⟨pc+8143,y⟩ ⟨pc+8109,z⟩ t ∧
      t ≤ 165+170*d.vol+48*x.time ∧ Returned q j f key x.val z ∧ Keep y.mem z.mem (stride q) j := by
  dsimp only
  obtain ⟨a,b⟩ := h.route.cons
  obtain ⟨b,d₀⟩ := b.cons
  obtain ⟨d₀,last⟩ := d₀.cons
  have test := no (w := width q) (y := y) a (by rw [e,s.zero]; omega)
  obtain ⟨bad,out⟩ := reject (key := key) h s.toControl hw
  cases l with
  | none =>
    have left := yes (w := width q) (y := y) b (by rw [e,one]; rfl)
    have go := (show Runs _ _ _ _ 2 from .head _ _ _ _ test (.single left)).trans bad
    exact ⟨_,_,ordinary hp go,by omega,by cases r' <;> exact out,fun _ _ _ => rfl⟩
  | some L =>
    have left := no (w := width q) (y := y) b (by rw [e,one]; simp)
    have start : Runs (width q) Q ⟨pc+8143,y⟩ ⟨pc+8145,y⟩ 2 := .head _ _ _ _ test (.single left)
    cases r' with
    | none =>
      have right := yes (w := width q) (y := y) d₀ (by rw [flag,s.zero]; rfl)
      exact ⟨_,_,ordinary hp (start.trans (.head _ _ _ _ right bad)),by omega,out,
        fun _ _ _ => rfl⟩
    | some R =>
      have right := no (w := width q) (y := y) d₀ (by rw [flag,s.zero]; simp)
      obtain ⟨u,t,run,le,live,mark,stay⟩ := combine_run c s hw g na nb (ans R rfl)
      have go := start.trans (.head _ _ _ _ right
        (.head _ _ _ _ (jmp last.single) (placed run h.merge)))
      obtain ⟨z,call,r,keep⟩ := service h hp limit c live mark
      obtain ⟨val,time⟩ := Merge.join_eq d oracleFree k p L R
      rw [val,time]
      refine ⟨z,_,(ordinary hp go).seq call,?_,r,stay.trans keep⟩
      have := Budgets.charge_le d (Merge.W d p L R) k
      omega

theorem join (h : Sites Q pc worker) (hp : ¬Q.ReadsWidth) (limit : k ≤ root) (c : Context q j f k key d p)
    (s : Returned q (j+stride q) (f-1) (childKey key p.B) r' y)
    (g : Joined q j k key d p l y.mem) :
    let x := d.join oracleFree k p l r'
    ∃ z t, Visits q root Q pc worker ⟨pc+8109,y⟩ ⟨pc+8109,z⟩ t ∧
      t ≤ 199+170*d.vol+48*x.time ∧ Returned q j f key x.val z ∧ Keep y.mem z.mem (stride q) j := by
  obtain ⟨v,pop,fm,mem,flag,stage,na,nb,one⟩ := openFrame h c s.toControl g.current.header
  obtain ⟨z,_,go,le,done,keep⟩ := dispatch h hp limit c fm (mem.symm ▸ s.words)
    (mem.symm ▸ g) (mem.symm ▸ s.result) stage (flag.trans s.flag) na nb one
  rw [mem] at keep
  exact ⟨z,_,(ordinary hp pop).seq go,by omega,done,keep⟩

end DFVS.Flat.RecRAM
