import LinkCall

/-! # A two-way branch and a backward branch inside relocatable code

Register zero is the scratch word of each test. The negative branch
uses one extra jump. The loop test compares a continuation bit with zero.
-/
namespace DFVS.Flat.LinkIf
open Cslib.WordRAM
open Link (Arg At Segment)

variable {r : Fin 48} {c w t u : ℕ} {A B : Segment 48} {y z x : Data 48}

def branch (r : Fin 48) (c : ℕ) (A B : Segment 48) : Segment 48 where
  size := 2+B.size+1+A.size
  code pc := [.op (.const 0 c),.branch (.eq r 0) (pc+2+B.size+1)] ++
    B.code (pc+2) ++ [.jump (pc+2+B.size+1+A.size)] ++ A.code (pc+2+B.size+1)
  length pc := by rw [List.length_append,List.length_append,List.length_append,A.length,B.length]; rfl

theorem good (r : Fin 48) (c : ℕ) (a : A.Good) (b : B.Good) : (branch r c A B).Good := by
  intro pc
  refine Link.Fixed.append (Link.Fixed.append (Link.Fixed.append ?_ (b _)) ?_) (a _)
  all_goals simp [Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,
    Instr.ReadsWidth,Op.ReadsWidth]

theorem yes (h : r ≠ 0) (hw : Fits w c) (eq : y.regs r = c) (B : Segment 48)
    (a : A.RunsTo w (y.set 0 c) z t) : (branch r c A B).RunsTo w y z (2+t) := by
  intro Q pc code
  have init := code.left.left.left.cons
  have enter := code.right
  rw [List.length_append,List.length_append,B.length,← Nat.add_assoc,← Nat.add_assoc] at enter
  have set : Next w Q ⟨pc,y⟩ ⟨pc+1,y.set 0 c⟩ :=
    step_op (s := ⟨pc,y⟩) init.1 (Data.put_of_fits hw)
  have take : Next w Q ⟨pc+1,y.set 0 c⟩ ⟨pc+2+B.size+1,y.set 0 c⟩ := by
    unfold Next
    rw [step_branch init.2.single,if_pos (show (Cond.eq r 0).Holds (y.set 0 c) by
      change (y.set 0 c).regs r = (y.set 0 c).regs 0
      simp [h,eq])]
  have run := (show Runs _ _ _ _ 2 from .head _ _ _ _ set (.single take)).trans (a enter)
  change Runs _ _ _ ⟨pc+(2+B.size+1+A.size),z⟩ _
  rw [← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  exact run

theorem no (h : r ≠ 0) (hw : Fits w c) (ne : y.regs r ≠ c) (A : Segment 48)
    (b : B.RunsTo w (y.set 0 c) z t) : (branch r c A B).RunsTo w y z (2+t+1) := by
  intro Q pc code
  have init := code.left.left.left.cons
  have enter := code.left.left.right
  have last := code.left.right.single
  rw [List.length_append,B.length,← Nat.add_assoc] at last
  have set : Next w Q ⟨pc,y⟩ ⟨pc+1,y.set 0 c⟩ :=
    step_op (s := ⟨pc,y⟩) init.1 (Data.put_of_fits hw)
  have take : Next w Q ⟨pc+1,y.set 0 c⟩ ⟨pc+2,y.set 0 c⟩ := by
    unfold Next
    rw [step_branch init.2.single,if_neg (show ¬(Cond.eq r 0).Holds (y.set 0 c) by
      change (y.set 0 c).regs r ≠ (y.set 0 c).regs 0
      simp [h,ne])]
  have run := (show Runs _ _ _ _ 2 from .head _ _ _ _ set (.single take)).trans (b enter)
  change Runs _ _ _ ⟨pc+(2+B.size+1+A.size),z⟩ _
  rw [← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
  exact run.trans (.single (step_jump (s := ⟨pc+2+B.size,z⟩) last))

def loop (A : Segment 48) : Segment 48 where
  size := A.size+2
  code pc := A.code pc ++ [.op (.const 0 0),.branch (.lt 0 42) pc]
  length pc := by rw [List.length_append,A.length]; rfl

theorem loop_good (a : A.Good) : (loop A).Good := by
  intro pc
  refine Link.Fixed.append (a _) ?_
  simp [Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,
    Instr.ReadsWidth,Op.ReadsWidth]

theorem stop (a : A.RunsTo w y z t) (flag : z.regs 42 = 0) :
    (loop A).RunsTo w y (z.set 0 0) (t+2) := by
  intro Q pc code
  have tail := code.right
  rw [A.length] at tail
  have set : Next w Q ⟨pc+A.size,z⟩ ⟨pc+A.size+1,z.set 0 0⟩ :=
    step_op (s := ⟨pc+A.size,z⟩) tail.cons.1 (Data.put_of_fits (fits_zero w))
  have skip : Next w Q ⟨pc+A.size+1,z.set 0 0⟩ ⟨pc+A.size+2,z.set 0 0⟩ := by
    unfold Next
    rw [step_branch tail.cons.2.single,if_neg (show ¬(Cond.lt 0 42).Holds (z.set 0 0) by
      change ¬ (z.set 0 0).regs 0 < (z.set 0 0).regs 42
      simp [flag])]
  change Runs _ _ _ ⟨pc+(A.size+2),_⟩ _
  rw [← Nat.add_assoc]
  exact (a code.left).trans (.head _ _ _ _ set (.single skip))

theorem again (a : A.RunsTo w y z t) (flag : z.regs 42 = 1)
    (b : (loop A).RunsTo w (z.set 0 0) x u) :
    (loop A).RunsTo w y x (t+2+u) := by
  intro Q pc code
  have tail := code.right
  rw [A.length] at tail
  have set : Next w Q ⟨pc+A.size,z⟩ ⟨pc+A.size+1,z.set 0 0⟩ :=
    step_op (s := ⟨pc+A.size,z⟩) tail.cons.1 (Data.put_of_fits (fits_zero w))
  have take : Next w Q ⟨pc+A.size+1,z.set 0 0⟩ ⟨pc,z.set 0 0⟩ := by
    unfold Next
    rw [step_branch tail.cons.2.single,if_pos (show (Cond.lt 0 42).Holds (z.set 0 0) by
      change (z.set 0 0).regs 0 < (z.set 0 0).regs 42
      simp [flag])]
  exact ((a code.left).trans (show Runs _ _ _ _ 2 from .head _ _ _ _ set (.single take))).trans (b code)

end DFVS.Flat.LinkIf
