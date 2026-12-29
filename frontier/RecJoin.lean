import RecNext

/-! # Combining two successful replies after the second return -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Arg Segment Layout)
open Slots (Words width BankAt GraphAt Space WritesIn Keep stride Reply)
open LinkFlow (Keeps)
open Indexed (Mask Division)
open Indexed.RecControl (Answer)
open Induce (childKey Mem Marks)

variable {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {d : Indexed.Data V}
  {p : Division V} {q j f k : ℕ} {y z : Data 48}
  {a : Mask ↥(Indexed.read p.A)} {b : Mask ↥(Indexed.read p.B)}

def mergeArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.const 2 1,.const 3 1,.copy 4 43,
  .bin .add 5 28 28,.bin .add 5 4 5,.const 6 0,.const 7 0,.const 8 0,.const 9 0,.const 10 0,
  .copy 11 27,.const 12 2,.bin .mul 12 12 27,.const 13 3,.bin .mul 13 13 27,
  .const 14 4,.bin .mul 14 14 27,.const 15 5,.bin .mul 15 15 27,
  .const 16 6,.bin .mul 16 16 27,.const 17 7,.bin .mul 17 17 27,.const 18 0]

def merge := Link.call (Layout.low (by decide : 18+2 ≤ 48)) mergeArgs Merge.program 0 0

theorem merge_good : merge.Good := Link.call_good _ _ Merge.fixed.2 _ _

set_option maxHeartbeats 1500000 in
theorem merge_run (h : Context q j f k key d p) (s : Frame y d q j f k p)
    (hw : Words (width q) y.mem) (g : Store.Parent y.mem q key d p)
    (l : BankAt y.mem (childKey key p.A) a (3*q))
    (r : BankAt y.mem (childKey key p.B) b (4*q)) :
    ∃ z u, merge.RunsTo (width q) y z u ∧ u ≤ 48*d.vs.length+36 ∧
      Entry q j f k key d z ∧ Marks z.mem key (Merge.W d p a b) (7*q) (8*q) ∧
      Keep y.mem z.mem (stride q) j := by
  have room := h.space.enough
  have small := h.small
  have ht := h.size
  unfold Indexed.Data.vol at small
  unfold stride at room
  have hi : Fits (width q) (8*q+2*d.vs.length) := room.of_le (by omega)
  obtain ⟨N,m⟩ := Merge.merge h.valid h.names.lt h.names.inj le_rfl hi g.graph g.a g.b g.s
    (l := a) (r := b) ⟨fun v => by have := (inherited h.names p.A).lt v; omega,l⟩
    ⟨fun v => by have := (inherited h.names p.B).lt v; omega,r⟩
  let x := (Merge.entry y.mem d q (8*q) true true).data
  have hx : x.Bounded (width q) := Merge.bounded hw le_rfl hi h.space.one (.refl _)
  have ok : Arg.Safe (width q) y mergeArgs := by
    simp [mergeArgs,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,
      s.volume,s.active,s.n]
    unfold Fits at *; omega
  have reg (i : Fin 18) :
      (Arg.eval y mergeArgs).regs ((Layout.low (by decide : 18+2 ≤ 48)).reg i) = x.regs i := by
    fin_cases i <;> first | rfl | simp [x,Merge.entry,Merge.Bank.data,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,mergeArgs,Function.update,s.volume,s.active,s.n,two_mul]
  obtain ⟨u,t,go,le,eq⟩ := m.trace
  have stop : step (width q) Merge.program ⟨26,u.data⟩ = .halt 1 :=
    step_halt (s := ⟨26,u.data⟩) (i := 1) rfl
  obtain ⟨v,run,_,mem,fr⟩ := Link.native (limit := 26) (by decide : 18+2 ≤ 48) (by decide)
    (by simp [mergeArgs,Arg.dest]) Merge.fixed.2.2 ok hx reg rfl rfl go stop 0
  have me : v.mem = N := mem.trans eq
  clear eq
  subst N
  have words : Words (width q) v.mem := by
    rw [mem]
    exact (Merge.bounded hw le_rfl hi h.space.one go).2
  refine ⟨v,_,run,?_,⟨s.toLocal.frame (fun i hi => fr i hi (by omega)),
    Block.HoldsList.frame g.graph (fun i l _ => m.frame _ (.inr l)),words⟩,
    m.union,fun i l _ => m.frame _ (.inr (by unfold stride at l; omega))⟩
  rw [Link.ticks,show mergeArgs.length = 26 from rfl]
  omega

def combine :=
  ((restore.seq (scatter 36 38 30 34 3 3)).seq (scatter 37 39 34 34 7 4)).seq merge

theorem combine_good : combine.Good :=
  (((transfer_good _ _ _ _).seq (scatter_good _ _ _ _ _ _)).seq
    (scatter_good _ _ _ _ _ _)).seq merge_good

set_option maxHeartbeats 1800000 in
theorem combine_run (h : Context q j f k key d p) (s : Frame y d q j f k p)
    (hw : Words (width q) y.mem) (g : Joined q j k key d p (some a) y.mem)
    (na : y.regs 38 = (d.induce p.A).val.vs.length)
    (nb : y.regs 39 = (d.induce p.B).val.vs.length)
    (r : BankAt y.mem (childKey key p.B) b (7*q)) :
    ∃ z u, combine.RunsTo (width q) y z u ∧ u ≤ 160+170*d.vol ∧
      Entry q j f k key d z ∧ Marks z.mem key (Merge.W d p a b) (7*q) (8*q) ∧
      Keep y.mem z.mem (stride q) j := by
  have lo := h.space.above
  have room := h.space.room
  unfold stride at lo room
  have ka := inherited h.names p.A
  have kb := inherited h.names p.B
  have va := smallChild h.small p.A
  have vb := smallChild h.small p.B
  obtain ⟨u,r₁,m₁,sv,mid⟩ := restore_run s h.space h.valid h.names h.small hw g.current.saved
  have loc := s.frame m₁.same
  have l := g.reply a rfl
  obtain ⟨v,r₂,m₂,L⟩ := moveMask 36 38 30 34 3 3 (by decide) (by decide) (by decide) (by decide)
    loc.left ((m₁.same _ (by decide)).trans na) (s := j+3*q) (by rw [loc.start])
    (t := 3*q) (by rw [loc.zero,Nat.zero_add]) loc.volume (h.valid.induce p.A) ka va m₁.words
    (room.of_le (by omega)) (room.of_le (by omega)) (room.of_le (by omega))
    (by omega) (by omega) (graphFrame g.previous (m₁.frame.keep (.inr (by omega))) va)
    (l.frame ka.lt (m₁.frame.keep (.inr (by omega))))
  have fr := m₁.same.trans m₂.same
  have loc' := s.frame fr
  have atRight := graphFrame g.current.child
    ((m₁.frame.keep (.inr (by omega))).trans (m₂.frame.keep (.inr (by omega)))) vb
  have answer := r.frame kb.lt ((mid.sub (by omega) (by omega)).trans (m₂.frame.keep (.inr (by omega))))
  obtain ⟨x,r₃,m₃,R⟩ := moveMask 37 39 34 34 7 4 (by decide) (by decide) (by decide) (by decide)
    loc'.right ((fr _ (by decide)).trans nb) (by rw [loc'.zero,Nat.zero_add])
    (t := 4*q) (by rw [loc'.zero,Nat.zero_add]) loc'.volume (h.valid.induce p.B) kb vb m₂.words
    (room.of_le (by omega)) (room.of_le (by omega)) (room.of_le (by omega))
    (by omega) (by omega) atRight answer
  have original := savedFrame sv h.names h.small (N := x.mem)
    (fun i l => (m₃.frame i (by omega)).trans (m₂.frame i (by omega)))
  have left := L.frame ka.lt (m₃.frame.keep (.inl (by omega)))
  obtain ⟨z,_,r₄,le,out,merged,kept⟩ := merge_run h (loc'.frame m₃.same) m₃.words
    (original.active h.names.lt) left R
  refine ⟨z,_,((r₁.seq r₂).seq r₃).seq r₄,?_,out,merged,?_⟩
  · have := (RegionTest.sizes d p.A).1
    have := (RegionTest.sizes d p.B).1
    unfold transferTime scatterTime graphTime Indexed.Data.vol at *
    omega
  exact (((m₁.frame.keep (.inr (by unfold stride; omega))).trans
    (m₂.frame.keep (.inr (by unfold stride; omega)))).trans
    (m₃.frame.keep (.inr (by unfold stride; omega)))).trans kept

end DFVS.Flat.RecRAM
