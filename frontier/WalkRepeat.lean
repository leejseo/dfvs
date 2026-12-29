import LinkChoice

/-! # A loop with a test at its head -/
namespace DFVS.Flat.Link.Segment
open Cslib.WordRAM
variable {R w t n : ℕ} {A : Segment R} {y z x : Data R} {c : Cond R}

def repeatUntil (c : Cond R) (A : Segment R) : Segment R where
  size := 1+A.size+1
  code pc := [.branch c (pc+(1+A.size+1))] ++ A.code (pc+1) ++ [.jump pc]
  length pc := by simp only [List.length_append,List.length_cons,List.length_nil,A.length]

theorem Good.repeatUntil (c : Cond R) (ha : A.Good) : (repeatUntil c A).Good := by
  intro pc
  have br (p : ℕ) : Fixed [.branch c p] := by
    simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]
  have jp (p : ℕ) : Fixed (r:=R) [.jump p] := by
    simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]
  exact ((br _).append (ha _)).append (jp _)

theorem RunsTo.stop (A : Segment R) (h : c.Holds y) :
    (repeatUntil c A).RunsTo w y y 1 := by
  intro Q pc loc
  refine .single ?_
  unfold Next
  rw [step_branch loc.left.left.single,if_pos h]
  rfl

theorem RunsTo.again (r : A.RunsTo w y z t) (h : ¬ c.Holds y)
    (tail : (repeatUntil c A).RunsTo w z x n) :
    (repeatUntil c A).RunsTo w y x (t+2+n) := by
  intro Q pc loc
  have test : Next w Q ⟨pc,y⟩ ⟨pc+1,y⟩ := by
    unfold Next
    rw [step_branch loc.left.left.single,if_neg h]
  have arm : At Q (pc+1) (A.code (pc+1)) := loc.left.right
  have last := loc.right
  simp only [List.length_append,List.length_cons,List.length_nil,A.length,← Nat.add_assoc] at last
  rw [show t+2+n = 1+t+1+n by omega]
  exact (((show Runs _ _ _ _ 1 from .single test).trans (r arm)).trans
    (.single (step_jump last.single))).trans (tail loc)

end DFVS.Flat.Link.Segment
