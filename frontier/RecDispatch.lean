import RecProgram

/-! # Entry tests and dispatch to the left subtree -/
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


theorem yes (h : Q[a]? = some (.branch (.eq i r) b)) (e : y.regs i = y.regs r) :
    Next w Q ⟨a,y⟩ ⟨b,y⟩ := by
  unfold Next
  rw [step_branch (s := ⟨a,y⟩) h,if_pos (show (Cond.eq i r).Holds y from e)]

theorem no (h : Q[a]? = some (.branch (.eq i r) b)) (e : y.regs i ≠ y.regs r) :
    Next w Q ⟨a,y⟩ ⟨a+1,y⟩ := by
  unfold Next
  rw [step_branch (s := ⟨a,y⟩) h,if_neg (show ¬(Cond.eq i r).Holds y from e)]

theorem jmp (h : Q[a]? = some (.jump b)) : Next w Q ⟨a,y⟩ ⟨b,y⟩ :=
  step_jump (s := ⟨a,y⟩) h

theorem set (h : Q[a]? = some (.op (.const i b))) (fit : Fits w b) :
    Next w Q ⟨a,y⟩ ⟨a+1,y.set i b⟩ :=
  step_op (s := ⟨a,y⟩) h (Data.put_of_fits fit)

theorem placed {s : Segment 48} (run : s.RunsTo w y z t)
    (site : At Q (pc+a) (s.code (pc+a))) :
    Runs w Q ⟨pc+a,y⟩ ⟨pc+(a+s.size),z⟩ t := by
  rw [← Nat.add_assoc]
  exact run site

theorem reject (h : Sites Q pc worker) (s : Control y q j f) (hw : Words (width q) y.mem) :
    Runs (width q) Q ⟨pc+8107,y⟩ ⟨pc+8109,y.set 41 0⟩ 2 ∧
      Returned q j f key none (y.set 41 0) :=
  ⟨.head _ _ _ _ (set h.fail.cons.1 (fits_zero _)) (.single (jmp h.fail.cons.2.single)),
    ⟨s.volume,s.start,s.fuel,s.bits,s.high⟩,hw,rfl,by intro v hv; contradiction⟩

theorem control0 (s : Control y q j f) (a : ℕ) : Control (y.set 0 a) q j f :=
  ⟨s.volume,s.start,s.fuel,s.bits,s.high⟩

theorem exhausted (h : Sites Q pc worker) (s : Entry q j f k key d y) (hf : f = 0) :
    ∃ z, Runs (width q) Q ⟨pc,y⟩ ⟨pc+8109,z⟩ 4 ∧
      Returned q j f key none z ∧ z.mem = y.mem := by
  obtain ⟨run,done⟩ := reject (key := key) h (control0 s.toControl 0) s.words
  have e : (y.set 0 0).regs 31 = (y.set 0 0).regs 0 := s.fuel.trans hf
  exact ⟨_,.head _ _ _ _ (set h.head.cons.1 (fits_zero _))
    (.head _ _ _ _ (yes h.head.cons.2.cons.1 e) run),done,rfl⟩

theorem positive (h : Sites Q pc worker) (s : Entry q j f k key d y) (hf : f ≠ 0) :
    Runs (width q) Q ⟨pc,y⟩ ⟨pc+2,y.set 0 0⟩ 2 ∧
      Entry q j f k key d (y.set 0 0) := by
  have e : (y.set 0 0).regs 31 ≠ (y.set 0 0).regs 0 :=
    show y.regs 31 ≠ 0 by rw [s.fuel]; exact hf
  exact ⟨.head _ _ _ _ (set h.head.cons.1 (fits_zero _))
    (.single (no h.head.cons.2.cons.1 e)),
    ⟨control0 s.toControl 0,s.budget,s.n,s.m⟩,s.graph,s.words⟩

theorem vacuous (h : Sites Q pc worker) (s : Entry q j f k key d y) (hf : f ≠ 0)
    (hd : d.Valid) (hv : d.vol ≤ q) (e : d.vs.isEmpty = true) :
    ∃ z, Runs (width q) Q ⟨pc,y⟩ ⟨pc+8109,z⟩ 5 ∧
      Returned q j f key (some Indexed.zero) z ∧ z.mem = y.mem := by
  obtain ⟨run,r⟩ := positive h s hf
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have he := List.isEmpty_iff.mp e
  have zero : (y.set 0 0).regs 28 = (y.set 0 0).regs 0 := by rw [r.n,he]; rfl
  have go : Runs (width q) Q ⟨pc+2,y.set 0 0⟩ ⟨pc+8109,(y.set 0 0).set 41 1⟩ 3 :=
    .head _ _ _ _ (yes h.head.cons.2.cons.2.single zero)
      (.head _ _ _ _ (set h.pass.cons.1 ((Pivot.room hq).of_le (by omega)))
        (.single (jmp h.pass.cons.2.single)))
  refine ⟨_,run.trans go,⟨⟨s.volume,s.start,s.fuel,s.bits,s.high⟩,s.words,rfl,?_⟩,rfl⟩
  intro a _ v
  have := hd.verts.all v
  rw [he] at this
  contradiction

theorem failed (h : Sites Q pc worker) (s : Planned y q j f k key d none) :
    ∃ z, Runs (width q) Q ⟨pc+7839,y⟩ ⟨pc+8109,z⟩ 3 ∧
      Returned q j f key none z ∧ z.mem = y.mem := by
  have e : y.regs 41 = y.regs 38 := s.flag.trans s.prior.symm
  obtain ⟨run,done⟩ := reject (key := key) h s.toControl s.words
  exact ⟨_,.head _ _ _ _ (yes h.choice.single e) run,done,rfl⟩

variable [Fintype V] [DecidableEq V]

theorem planning (h : Sites Q pc worker) (s : Entry q j f k key d y)
    (hs : Space (width q) q j) (hf : Fits (width q) f) (lim : j ≤ 42*(q*q))
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (pos : f ≠ 0) (ne : d.vs.isEmpty ≠ true) :
    ∃ z t, Runs (width q) Q ⟨pc,y⟩ ⟨pc+7839,z⟩ t ∧ t ≤ 32+240*(d.split k).time ∧
      Keep y.mem z.mem (stride q) j ∧ Planned z q j f k key d (d.split k).val := by
  obtain ⟨run,r⟩ := positive h s pos
  have e : (y.set 0 0).regs 28 ≠ (y.set 0 0).regs 0 := by
    rw [r.n]; exact fun x => ne (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp x))
  obtain ⟨z,_,go,time,keep,done⟩ := plan_run r hs hf lim hd hn hv hk
  exact ⟨z,_,run.trans (.head _ _ _ _ (no h.head.cons.2.cons.2.single e)
    (placed go h.split)),by omega,keep,done⟩

omit [DecidableEq V] in
theorem launch (h : Sites Q pc worker) (c : Context q j f k key d p)
    (s : Planned y q j f k key d (some p)) :
    ∃ z t, Runs (width q) Q ⟨pc+7839,y⟩ ⟨pc,z⟩ t ∧ t ≤ 162+140*d.vol ∧
      Entry q (j+stride q) (f-1) p.budget (childKey key p.A) (d.induce p.A).val z ∧
      Waiting q j k 0 0 (j+10*q) key d p p.A z.mem ∧ Keep y.mem z.mem (stride q) j := by
  have e : y.regs 41 ≠ y.regs 38 := by rw [s.flag,s.prior]; simp
  obtain ⟨r₁,fm⟩ := initiate (p := p) s.toLocal s.budget' c.space
  obtain ⟨z,_,r₂,le,out,w,kept⟩ :=
    first_run c fm s.words (s.ready p rfl) s.stage s.prior
  have go := (placed r₁ h.address).trans ((placed r₂ h.left).trans (.single (jmp h.jump.single)))
  exact ⟨z,_,.head _ _ _ _ (no h.choice.single e) go,by omega,out,w,kept⟩

end DFVS.Flat.RecRAM
