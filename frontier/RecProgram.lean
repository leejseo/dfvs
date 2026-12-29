import RecJoin
import RecPlan

/-! # The recursive dispatcher

All program-counter targets are static. Stack allocation and return
addresses of recursive calls use no computed jumps. The restoration
segment has exactly one occurrence and one continuation.
-/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Arg Segment At Fixed)

variable {Q : Program .standard 48} {pc : ℕ} {worker : Segment 48}

def assembly (pc : ℕ) (worker : Segment 48) : Program .standard 48 :=
  [.op (.const 0 0),.branch (.eq 31 0) (pc+8107),.branch (.eq 28 0) (pc+8105)] ++ (
  plan.code (pc+3) ++ (
  [.branch (.eq 41 38) (pc+8107)] ++ (
  (Segment.assignments initArgs).code (pc+7840) ++ (
  first.code (pc+7850) ++ (
  [.jump pc] ++ (
  [.op (.const 41 1),.jump (pc+8109)] ++ (
  [.op (.const 41 0),.jump (pc+8109)] ++ (
  [.op (.const 0 14),.op (.bin .mul 0 0 27),.branch (.eq 30 0) (pc+8600+worker.size+1)] ++ (
  pop.code (pc+8112) ++ (
  [.branch (.eq 42 34) (pc+8147),.branch (.eq 42 1) (pc+8107),
    .branch (.eq 41 34) (pc+8107),.jump (pc+8311)] ++ (
  nextChild.code (pc+8147) ++ (
  [.jump pc] ++ (
  combine.code (pc+8311) ++ (
  worker.code (pc+8600) ++ (
  [.jump (pc+8109)])))))))))))))))

set_option maxRecDepth 3000 in
theorem assembly_length (pc : ℕ) (worker : Segment 48) :
    (assembly pc worker).length = 8600+worker.size+1 := by
  simp only [assembly,List.length_append,List.length_cons,List.length_nil,Segment.length,
    show plan.size = 7836 from rfl,show (Segment.assignments initArgs).size = 10 from rfl,
    show first.size = 254 from rfl,show pop.size = 31 from rfl,show nextChild.size = 163 from rfl,
    show combine.size = 289 from rfl]
  omega

def controller (worker : Segment 48) : Segment 48 :=
  ⟨8600+worker.size+1,fun pc => assembly pc worker,fun pc => assembly_length pc worker⟩

theorem controller_good (hw : worker.Good) : (controller worker).Good := by
  intro pc
  change Fixed (assembly pc worker)
  unfold assembly
  refine Link.Fixed.append ?_ ?_
  · simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]
  refine Link.Fixed.append (plan_good _) ?_
  refine Link.Fixed.append ?_ ?_
  · simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]
  refine Link.Fixed.append ((Segment.assignments_good _) _) ?_
  refine Link.Fixed.append (first_good _) ?_
  refine Link.Fixed.append ?_ ?_
  · simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]
  refine Link.Fixed.append ?_ ?_
  · simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]
  refine Link.Fixed.append ?_ ?_
  · simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]
  refine Link.Fixed.append ?_ ?_
  · simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth,Op.bin]
  refine Link.Fixed.append (pop_good _) ?_
  refine Link.Fixed.append ?_ ?_
  · simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]
  refine Link.Fixed.append (next_good _) ?_
  refine Link.Fixed.append ?_ ?_
  · simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]
  refine Link.Fixed.append (combine_good _) ?_
  refine Link.Fixed.append (hw _) ?_
  simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]

structure Sites (Q : Program .standard 48) (pc : ℕ) (worker : Segment 48) : Prop where
  head : At Q pc [.op (.const 0 0),.branch (.eq 31 0) (pc+8107),.branch (.eq 28 0) (pc+8105)]
  split : At Q (pc+3) (plan.code (pc+3))
  choice : At Q (pc+7839) [.branch (.eq 41 38) (pc+8107)]
  address : At Q (pc+7840) ((Segment.assignments initArgs).code (pc+7840))
  left : At Q (pc+7850) (first.code (pc+7850))
  jump : At Q (pc+8104) [.jump pc]
  pass : At Q (pc+8105) [.op (.const 41 1),.jump (pc+8109)]
  fail : At Q (pc+8107) [.op (.const 41 0),.jump (pc+8109)]
  ret : At Q (pc+8109) [.op (.const 0 14),.op (.bin .mul 0 0 27),.branch (.eq 30 0) (pc+8600+worker.size+1)]
  up : At Q (pc+8112) (pop.code (pc+8112))
  route : At Q (pc+8143) [.branch (.eq 42 34) (pc+8147),.branch (.eq 42 1) (pc+8107),
    .branch (.eq 41 34) (pc+8107),.jump (pc+8311)]
  right : At Q (pc+8147) (nextChild.code (pc+8147))
  back : At Q (pc+8310) [.jump pc]
  merge : At Q (pc+8311) (combine.code (pc+8311))
  call : At Q (pc+8600) (worker.code (pc+8600))
  resume : At Q (pc+8600+worker.size) [.jump (pc+8109)]

private theorem cut {A B : Program .standard 48} {i : ℕ} (n : ℕ)
    (h : At Q (pc+i) (A ++ B)) (len : A.length = n) :
    At Q (pc+i) A ∧ At Q (pc+(i+n)) B := by
  exact ⟨h.left,by rw [← Nat.add_assoc,← len]; exact h.right⟩

set_option maxHeartbeats 900000 in
theorem sites (h : At Q pc ((controller worker).code pc)) : Sites Q pc worker := by
  change At Q pc (assembly pc worker) at h
  unfold assembly at h
  have head := h.left
  have r := h.right
  change At Q (pc+3) _ at r
  obtain ⟨split,r⟩ := cut 7836 r (by rw [Segment.length]; rfl)
  obtain ⟨choice,r⟩ := cut 1 r rfl
  obtain ⟨address,r⟩ := cut 10 r (by rw [Segment.length]; rfl)
  obtain ⟨left,r⟩ := cut 254 r (by rw [Segment.length]; rfl)
  obtain ⟨jump,r⟩ := cut 1 r rfl
  obtain ⟨pass,r⟩ := cut 2 r rfl
  obtain ⟨fail,r⟩ := cut 2 r rfl
  obtain ⟨ret,r⟩ := cut 3 r rfl
  obtain ⟨up,r⟩ := cut 31 r (by rw [Segment.length]; rfl)
  obtain ⟨route,r⟩ := cut 4 r rfl
  obtain ⟨right,r⟩ := cut 163 r (by rw [Segment.length]; rfl)
  obtain ⟨back,r⟩ := cut 1 r rfl
  obtain ⟨merge,r⟩ := cut 289 r (by rw [Segment.length]; rfl)
  have resume := r.right
  rw [worker.length] at resume
  exact ⟨head,split,choice,address,left,jump,pass,fail,ret,up,route,right,back,merge,r.left,resume⟩

end DFVS.Flat.RecRAM
