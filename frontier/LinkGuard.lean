import LinkCall

/-! # Conditional calls with a literal branch over a code fragment -/
namespace DFVS.Flat.LinkGuard
open Cslib.WordRAM
open Link (Arg Layout Segment At)
variable {y z : Data 48} {w t : ℕ} {a : Segment 48}

def onSuccess (a : Segment 48) : Segment 48 where
  size := 2+a.size
  code pc := [.op (.const 0 0),.branch (.eq 25 0) (pc+(2+a.size))] ++ a.code (pc+2)
  length pc := by rw [List.length_append,a.length]; rfl

theorem good (h : a.Good) : (onSuccess a).Good := by
  intro pc
  exact Link.Fixed.append (by
    simp [Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
      Op.ReadsWidth]) (h (pc+2))

theorem skip (a : Segment 48) (f : y.regs 25 = 0) :
    (onSuccess a).RunsTo w y (y.set 0 0) 2 := by
  intro Q pc h
  obtain ⟨init,u⟩ := h.cons
  have x : Next w Q ⟨pc,y⟩ ⟨pc+1,y.set 0 0⟩ :=
    step_op (s := ⟨pc,y⟩) init (Data.put_of_fits (fits_zero w))
  refine .head _ _ _ _ x (.single ?_)
  unfold Next
  rw [step_branch u.cons.1, if_pos (show (Cond.eq 25 0).Holds (y.set 0 0) from f)]
  rfl

theorem enter (f : y.regs 25 ≠ 0) (r : a.RunsTo w (y.set 0 0) z t) :
    (onSuccess a).RunsTo w y z (2+t) := by
  intro Q pc h
  obtain ⟨init,u⟩ := h.cons
  have x : Next w Q ⟨pc,y⟩ ⟨pc+1,y.set 0 0⟩ :=
    step_op (s := ⟨pc,y⟩) init (Data.put_of_fits (fits_zero w))
  have v : Next w Q ⟨pc+1,y.set 0 0⟩ ⟨pc+2,y.set 0 0⟩ := by
    unfold Next
    rw [step_branch u.cons.1, if_neg (show ¬(Cond.eq 25 0).Holds (y.set 0 0) from f)]
  change Runs _ _ _ ⟨pc+(2+a.size),z⟩ _
  rw [← Nat.add_assoc]
  exact (show Runs _ _ _ _ 2 from .head _ _ _ _ x (.single v)).trans (r u.cons.2)

theorem set (i : Fin 48) (m : ℕ) (hf : Fits w m) (y : Data 48) :
    (Segment.assignments [.const i m]).RunsTo w y (y.set i m) 1 :=
  Segment.assign (args := [.const i m]) ⟨hf,trivial⟩

end DFVS.Flat.LinkGuard
