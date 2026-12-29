import LinkExecute
import Accumulator

/-! # Redirecting the visit at address zero to the trial -/
namespace DFVS.Flat.LinkCarry
open Cslib.WordRAM
open SubsetLoop (program)
variable {w n : ℕ} {s t : State 7}

def counter : Program .standard 7 := .jump 11 :: program.tail

theorem fixed : counter.length = 11 ∧ Link.Fixed counter := by
  refine ⟨rfl,?_⟩
  simp [counter,program,Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,
    Instr.ReadsWidth,Op.ReadsWidth,Op.bin]

/-- Minimum number of steps from the carry test. -/
def distance : ℕ → ℕ
  | 0 => 7
  | 8 => 5
  | 9 => 6
  | 10 => 1
  | i => i-1

theorem moves (h : Next w program s t) : distance t.pc ≤ distance s.pc + 1 := by
  have hpc : s.pc < 11 := by
    by_contra! g
    have e : program[s.pc]? = none := List.getElem?_eq_none (by exact g)
    simp [Next,step,e] at h
  unfold Next step at h
  generalize s.pc = k at *
  have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [program,List.getElem?_cons_zero,List.getElem?_cons_succ] at h <;>
    try contradiction
  all_goals
    first | (split at h <;> cases h <;> simp [distance])
          | (cases h; simp [distance])

theorem advance (hs : s.pc ≠ 0) (h : Next w program s t) : Next w counter s t := by
  have e : counter[s.pc]? = program[s.pc]? := by
    cases eq : s.pc with
    | zero => contradiction
    | succ k => simp [counter,program]
  simpa only [Next,step,e] using h

theorem carries (r : Runs w program s t n) (hs : s.pc = 1) (hn : n ≤ 7) :
    Runs w counter s t n ∧ distance t.pc ≤ n := by
  induction r with
  | refl => exact ⟨.refl _,by rw [hs]; decide⟩
  | tail u v m _ h ih =>
    obtain ⟨go,le⟩ := ih (by omega)
    have nonzero : u.pc ≠ 0 := by
      intro hz
      rw [hz,show distance 0 = 7 by rfl] at le
      omega
    exact ⟨.tail _ _ _ _ go (advance nonzero h),(moves h).trans (Nat.succ_le_succ le)⟩

end DFVS.Flat.LinkCarry
