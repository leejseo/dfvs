import BackRewind

/-! # Retrying with the next budget in the same memory -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Segment At)
open Relocate (Code)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
open Restoration (other flag Frames bank unwind trials)
variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
    {q k h len i j pc t n K : ℕ} {key : V → ℕ} {v : V} {x y z : Data R}
    {M N T A : Mem} {X : Mask V} {Q : Code R} {F : Frames V}

def atTest (pc : ℕ) := pc+pass.size

def attempts : Segment R where
  size := pass.size+4
  code pc :=
    let beyond := atTest pc+4
    pass.code pc ++ [.branch (.eq 47 61) beyond,.branch (.eq 54 49) beyond,
      .op (.bin .add 54 54 61),.jump pc]
  length pc := by rw [List.length_append,Segment.length]; rfl

theorem attempts_good : attempts.Good := by
  intro pc
  refine (pass_good pc).append (Q:=[.branch (.eq 47 61) (atTest pc+4),
    .branch (.eq 54 49) (atTest pc+4),.op (.bin .add 54 54 61),.jump pc]) ?_
  simp [Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Trial (Q : Code R) (pc : ℕ) : Prop where
  body : At Q pc (pass.code pc)
  hit : Q[atTest pc]? = some (.branch (.eq 47 61) (atTest pc+4))
  last : Q[atTest pc+1]? = some (.branch (.eq 54 49) (atTest pc+4))
  inc : Q[atTest pc+2]? = some (.op (.bin .add 54 54 61))
  back : Q[atTest pc+3]? = some (.jump pc)

theorem trial (p : At Q pc (attempts.code pc)) : Trial Q pc := by
  have tail := p.right
  rw [pass.length] at tail
  exact ⟨p.left,tail.cons.1,tail.cons.2.cons.1,tail.cons.2.cons.2.cons.1,
    tail.cons.2.cons.2.cons.2.single⟩

set_option maxRecDepth 8000 in
omit [Fintype V] [DecidableEq V] in
theorem retry (p : Trial Q pc) (c : Info x q k n len) (hj : j < k) (hk : k ≤ q)
    (i : x.regs 54 = j) (bit : x.regs 47 = 0) :
    ∃ y, Runs (width q+1) Q ⟨atTest pc,x⟩ ⟨pc,y⟩ 4 ∧ Info y q k n len ∧
      y.regs 54 = j+1 ∧ y.regs 51 = x.regs 51 ∧ y.mem = x.mem := by
  have n₁ : Next (width q+1) Q ⟨atTest pc,x⟩ ⟨atTest pc+1,x⟩ := by
    have e : ¬(Cond.eq 47 61).Holds x := by
      change x.regs 47 ≠ x.regs 61; rw [bit,c.one]; decide
    unfold Next
    rw [step_branch p.hit,if_neg e]
  have n₂ : Next (width q+1) Q ⟨atTest pc+1,x⟩ ⟨atTest pc+2,x⟩ := by
    have e : ¬(Cond.eq 54 49).Holds x := by
      change x.regs 54 ≠ x.regs 49; rw [i,c.budget]; omega
    unfold Next
    rw [step_branch p.last,if_neg e]
  let y := x.set 54 (j+1)
  have n₃ : Next (width q+1) Q ⟨atTest pc+2,x⟩ ⟨atTest pc+3,y⟩ := by
    refine step_op (s:=⟨atTest pc+2,x⟩) p.inc ?_
    change x.put _ 54 (x.regs 54 + x.regs 61) = _
    rw [i,c.one,Data.put_of_fits ((Budgets.fits (show j+1 ≤ q by omega)).mono (Nat.le_succ _))]
  have n₄ : Next (width q+1) Q ⟨atTest pc+3,y⟩ ⟨pc,y⟩ := step_jump p.back
  refine ⟨y,.tail _ _ _ _ (.tail _ _ _ _ (.tail _ _ _ _ (.single n₁) n₂) n₃) n₄,
    c.change ?_,by simp [y],rfl,rfl⟩
  intro r hr
  have ne : r ≠ 54 := by
    have : (54 : Fin R).val = 54 := rfl
    omega
  simp [y,ne]

structure Tested (q k n len j h K : ℕ) (X : Option (Mask V)) (x : Data R) : Prop where
  info : Info x q k n len
  trial : X = none → x.regs 54 = j
  globalK : x.regs 51 = K
  reply : x.regs 47 = Accumulator.flag X
  addr : X.isSome = true → x.regs 57 = h

omit [Fintype V] [DecidableEq V] in
theorem tested {o : Option (Mask V)} (r : Result q k n len j 0 h K o x) :
    Tested q k n len j h K o x :=
  ⟨r.info,fun _ => r.trial,r.globalK,r.reply,fun e => (r.cursor e).input⟩

end DFVS.Flat.Back
