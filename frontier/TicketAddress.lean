import TicketFields

/-! # Word instructions locating a mask digit or cut digit -/
namespace DFVS.Flat.TicketQuery
open Cslib.WordRAM Finset
open Link (Arg Segment)
open TicketPatch (R)

variable {h b w i j : ℕ} {p : Profile h b} {u : p.Ticket} {y : Data R}

def masks : List (Arg R) := [.bin .add 277 67 260]

def cuts : List (Arg R) :=
  [.const 264 1,.bin .sub 265 110 264,.bin .sub 266 261 264,
    .bin .add 277 67 265,.bin .add 277 277 266]

def maskPtr := Segment.assignments masks
def cutPtr := Segment.assignments cuts

theorem maskPtr_good : maskPtr.Good := Segment.assignments_good _
theorem cutPtr_good : cutPtr.Good := Segment.assignments_good _

theorem assigned {A : List (Arg R)} (ok : Arg.Safe w y A) (hy : y.Bounded w)
    (dst : ∀ x ∈ A, 264 ≤ x.dest.val ∧ x.dest.val ≤ 285) (len : A.length ≤ 100) :
    Live w h y (Arg.eval y A) A.length := by
  refine ⟨Arg.mem _ _,?_,((Segment.assign ok) (Link.At.whole _)).bounded hy,by omega⟩
  intro i hi
  apply Arg.away
  rintro x hx rfl
  have := dst x hx
  omega

theorem offset_mask (d : Resident p u w y) (hy : y.Bounded w) (lev : y.regs 260 = i)
    (hi : i ∈ range (levels p.H-1)) :
    ∃ z t, maskPtr.RunsTo w y z t ∧ Live w h y z t ∧ z.regs 277 = y.regs 67+i ∧
      z.mem (z.regs 277) = (u.1 ⟨i,hi⟩).val := by
  have ok : Arg.Safe w y masks := by
    refine ⟨?_,True.intro⟩
    change Fits w (y.regs 67+y.regs 260)
    rw [lev]
    exact (d.mask hi).addr
  have eq : (Arg.eval y masks).regs 277 = y.regs 67+i := congrArg (y.regs 67+·) lev
  refine ⟨_,_,Segment.assign ok,assigned ok hy (by simp [masks,Arg.dest];decide) (by decide),eq,?_⟩
  rw [Arg.mem,eq]
  exact (d.mask hi).word

theorem offset_cut (d : Resident p u w y) (hy : y.Bounded w) (arg : y.regs 261 = j)
    (hj : j ∈ Icc 1 p.H) :
    ∃ z t, cutPtr.RunsTo w y z t ∧ Live w h y z t ∧ z.regs 277 = y.regs 67+(levels p.H-1)+(j-1) ∧
      z.mem (z.regs 277) = (u.2.1 ⟨j,hj⟩).val := by
  have ok : Arg.Safe w y cuts := by
    have last : Fits w (y.regs 67+(y.regs 110-1)+(y.regs 261-1)) := by
      rw [d.levels_eq,arg]
      exact (d.cut hj).addr
    exact ⟨RadixStep.small d.bits (show 1 ≤ h+b+3 by omega),
      (hy.1 110).of_le (Nat.sub_le _ 1),(hy.1 261).of_le (Nat.sub_le _ 1),
      last.of_le (Nat.le_add_right _ _),last,True.intro⟩
  have eq : (Arg.eval y cuts).regs 277 = y.regs 67+(levels p.H-1)+(j-1) := by
    change y.regs 67+(y.regs 110-1)+(y.regs 261-1) = _
    rw [d.levels_eq,arg]
  refine ⟨_,_,Segment.assign ok,assigned ok hy (by simp [cuts,Arg.dest];decide) (by decide),eq,?_⟩
  rw [Arg.mem,eq]
  exact (d.cut hj).word

end DFVS.Flat.TicketQuery
