import RecSpawn

/-! # Preserving the left reply and launching the right subproblem -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (Words width BankAt GraphAt Space WritesIn Keep stride Reply)
open LinkFlow (Keeps)
open Indexed (Mask Division)
open Indexed.RecControl (Answer)
open Induce (childKey Mem)

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V}
  {p : Division V} {q j t f k e a : ℕ} {y z : Data 48} {M N : Mem}

structure Returned (q j f : ℕ) (key : V → ℕ) (x : Answer V) (y : Data 48) : Prop
    extends Control y q j f where
  words : Words (width q) y.mem
  flag : y.regs 41 = x.isSome.toNat
  result : Reply y.mem key x (7*q)

variable [Fintype V] {x : Answer ↥(Indexed.read p.A)}

theorem inherited (hn : Keys.Names key q) (A : Mask V) :
    Keys.Names (childKey key A) q :=
  ⟨Induce.injective hn.inj _,fun v => hn.lt v.val⟩

def empty := Segment.assignments ([] : List (Arg 48))
def saveLeft := LinkIf.branch 41 0 empty (scatter 36 39 34 30 7 3)

theorem saveLeft_good : saveLeft.Good :=
  LinkIf.good _ _ (Segment.assignments_good _) (scatter_good _ _ _ _ _ _)

theorem saveLeft_run (h : Context q j f k key d p) (s : Frame y d q j f k p)
    (hw : Words (width q) y.mem) (g : GraphAt y.mem (childKey key p.A)
      (d.induce p.A).val (j+10*q)) (n : y.regs 39 = (d.induce p.A).val.vs.length)
    (flag : y.regs 41 = x.isSome.toNat) (ans : Reply y.mem (childKey key p.A) x (7*q)) :
    ∃ z u, saveLeft.RunsTo (width q) y z u ∧ u ≤ scatterTime d+3 ∧
      Moved (width q) y z (j+3*q) (j+4*q) ∧ Reply z.mem (childKey key p.A) x (j+3*q) := by
  have keep : Keeps y (y.set 0 0) := fun r hr => Function.update_of_ne (by omega : r ≠ 0) _ _
  cases x with
  | none =>
    have go : empty.RunsTo (width q) (y.set 0 0) (y.set 0 0) 0 := Segment.assign (args := []) trivial
    exact ⟨_,_,LinkIf.yes (by decide : (41 : Fin 48) ≠ 0) (fits_zero _) flag _ go,by omega,
      ⟨keep,hw,fun _ _ => rfl⟩,fun _ hx => by contradiction⟩
  | some l =>
    have room := h.space.room
    have lo := h.space.above
    unfold stride at room lo
    have loc := s.frame keep
    obtain ⟨z,go,m,b⟩ := moveMask 36 39 34 30 7 3 (by decide) (by decide) (by decide) (by decide)
      loc.left ((keep _ (by decide)).trans n) (by rw [loc.zero,Nat.zero_add])
      (t := j+3*q) (by rw [loc.start]) loc.volume (h.valid.induce p.A) (inherited h.names _)
      (smallChild h.small _) hw (room.of_le (by omega)) (room.of_le (by omega))
      (room.of_le (by omega)) (by omega) (by omega) g (ans l rfl)
    have nz : y.regs 41 ≠ 0 := by rw [flag]; simp
    refine ⟨_,_,LinkIf.no (by decide : (41 : Fin 48) ≠ 0) (fits_zero _) nz empty go,
      ?_,⟨keep.trans m.same,m.words,m.frame.widen le_rfl (by omega)⟩,?_⟩
    · have := (RegionTest.sizes d p.A).1
      unfold scatterTime; omega
    rintro _ h; cases h; exact b

def rightArgs : List (Arg 48) := [.copy 38 39,.const 42 1,.bin .add 42 42 41]

def nextChild := (saveLeft.seq (Segment.assignments rightArgs)).seq (spawn 37 1)

theorem next_good : nextChild.Good :=
  (saveLeft_good.seq (Segment.assignments_good _)).seq (spawn_good _ _)

structure Joined (q j k : ℕ) (key : V → ℕ) (d : Indexed.Data V) (p : Division V)
    (x : Answer ↥(Indexed.read p.A)) (M : Mem) : Prop where
  current : Waiting q j k (1+x.isSome.toNat) (d.induce p.A).val.vs.length
    (j+12*q) key d p p.B M
  previous : GraphAt M (childKey key p.A) (d.induce p.A).val (j+10*q)
  reply : Reply M (childKey key p.A) x (j+3*q)

theorem Joined.frame (h : Joined q j k key d p x M) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (ht : 2 ≤ q) (fr : Keep M N j (j+stride q)) :
    Joined q j k key d p x N :=
  ⟨h.current.frame hn hv ht (by omega) le_rfl fr,
    graphFrame h.previous (fr.sub (by omega) (by unfold stride; omega)) (smallChild hv p.A),
    h.reply.frame (inherited hn _).lt (fr.sub (by omega) (by unfold stride; omega))⟩

set_option maxHeartbeats 900000 in
theorem next_run (h : Context q j f k key d p) (s : Frame y d q j f k p)
    (hw : Words (width q) y.mem) (g : Waiting q j k 0 0 (j+10*q) key d p p.A y.mem)
    (n : y.regs 39 = (d.induce p.A).val.vs.length)
    (flag : y.regs 41 = x.isSome.toNat) (ans : Reply y.mem (childKey key p.A) x (7*q)) :
    ∃ z u, nextChild.RunsTo (width q) y z u ∧ u ≤ 100+75*d.vol ∧
      Entry q (j+stride q) (f-1) p.budget (childKey key p.B) (d.induce p.B).val z ∧
      Joined q j k key d p x z.mem ∧ Keep y.mem z.mem (stride q) j := by
  obtain ⟨u,_,r₁,l₁,m,reply⟩ := saveLeft_run h s hw g.child n flag ans
  have flag' := (m.same _ (by decide)).trans flag
  have le : 1+x.isSome.toNat ≤ 2 := by cases x <;> simp
  have hi := h.space.small
  have ht := h.size
  have ok : Arg.Safe (width q) u rightArgs := by
    simp [rightArgs,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,flag']
    unfold Fits at *; omega
  let v := Arg.eval u rightArgs
  have a : v.regs 38 = (d.induce p.A).val.vs.length := (m.same _ (by decide)).trans n
  have mark : v.regs 42 = 1+x.isSome.toNat := by
    simp [v,rightArgs,Arg.eval,Arg.assign,Arg.value,Arg.dest,Function.update,flag']
  have prev : (d.induce p.A).val.vs.length ≤ q := by
    have := smallChild h.small p.A
    unfold Indexed.Data.vol at this
    omega
  have b := s.frame m.same
  have loc : Frame v d q j f k p :=
    ⟨⟨⟨b.volume,b.start,b.fuel,b.bits,b.high⟩,b.budget,b.n,b.m⟩,
      b.zero,b.parent,b.left,b.right,b.child,b.active⟩
  have sv := savedFrame g.saved h.names h.small (fun i c => m.frame i (by omega))
  obtain ⟨z,_,r₂,l₂,out,fresh,untouched,kept,same⟩ := spawn_run 37 1 (by decide) loc.right
    le_rfl (by omega) le_rfl h loc m.words sv (A := p.B) (by rw [one_mul]; exact sv.b) le prev mark a
  refine ⟨z,_,(r₁.seq (Segment.assign ok)).seq r₂,?_,out,
    ⟨fresh,graphFrame g.child ?_ (smallChild h.small p.A),
      reply.frame (inherited h.names _).lt (kept.sub le_rfl (by omega))⟩,
    (m.frame.keep (.inl (by omega))).trans untouched⟩
  · unfold scatterTime Indexed.Data.vol at *
    rw [show rightArgs.length = 3 from rfl]
    omega
  exact (m.frame.keep (.inr (by omega))).trans (same.sub le_rfl (by omega))

end DFVS.Flat.RecRAM
