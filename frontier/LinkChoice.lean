import LinkCall

/-! # Two-way branches in the calling convention -/
namespace DFVS.Flat.Link.Segment
open Cslib.WordRAM
variable {R w t : ℕ} {A B : Segment R} {y z : Data R} {c : Cond R}

def choose (c : Cond R) (A B : Segment R) : Segment R where
  size := 1+B.size+1+A.size
  code pc := [.branch c (pc+1+B.size+1)] ++ B.code (pc+1) ++
    [.jump (pc+1+B.size+1+A.size)] ++ A.code (pc+1+B.size+1)
  length pc := by simp only [List.length_append,List.length_cons,List.length_nil,A.length,B.length]

theorem Good.choose (c : Cond R) (ha : A.Good) (hb : B.Good) : (choose c A B).Good := by
  intro pc
  have br (p : ℕ) : Fixed [.branch c p] := by
    simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]
  have jp (p : ℕ) : Fixed (r:=R) [.jump p] := by
    simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]
  exact (((br _).append (hb _)).append (jp _)).append (ha _)

theorem RunsTo.yes (r : A.RunsTo w y z t) (B : Segment R) (h : c.Holds y) :
    (choose c A B).RunsTo w y z (1+t) := by
  intro Q pc loc
  have test : Next w Q ⟨pc,y⟩ ⟨pc+1+B.size+1,y⟩ := by
    unfold Next
    rw [step_branch loc.left.left.left.single,if_pos h]
  have l := loc.right
  simp only [List.length_append,List.length_cons,List.length_nil,B.length,Nat.add_assoc] at l
  have arm : At Q (pc+1+B.size+1) (A.code (pc+1+B.size+1)) := by
    simpa only [Nat.add_assoc,Nat.zero_add] using l
  rw [show pc+(choose c A B).size = pc+1+B.size+1+A.size by unfold choose; simp; omega]
  exact (show Runs _ _ _ _ 1 from .single test).trans (r arm)

theorem RunsTo.no (r : B.RunsTo w y z t) (A : Segment R) (h : ¬c.Holds y) :
    (choose c A B).RunsTo w y z (1+t+1) := by
  intro Q pc loc
  have test : Next w Q ⟨pc,y⟩ ⟨pc+1,y⟩ := by
    unfold Next
    rw [step_branch loc.left.left.left.single,if_neg h]
  have arm : At Q (pc+1) (B.code (pc+1)) := loc.left.left.right
  have last := loc.left.right
  simp only [List.length_append,List.length_cons,List.length_nil,B.length,← Nat.add_assoc] at last
  rw [show pc+(choose c A B).size = pc+1+B.size+1+A.size by unfold choose; simp; omega]
  exact ((show Runs _ _ _ _ 1 from .single test).trans (r arm)).trans
    (.single (step_jump last.single))

end DFVS.Flat.Link.Segment
