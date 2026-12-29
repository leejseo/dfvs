import Slots

/-! # Initializing the median histogram -/
namespace DFVS.Flat.MedianClear
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words WritesIn)

def program : Program .standard 4 := [
  .branch (.eq 2 3) 4, .op (.store 2 0), .op (.bin .add 2 2 1), .jump 0, .halt 0]

theorem fixed : program.length = 5 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def bank (M : Mem) (i e : ℕ) : Data 4 := ⟨![0,1,i,e],M⟩

variable {w i e n : ℕ} {M N : Mem}

private theorem next (h : i < e) (hw : Fits w e) :
    Runs w program ⟨0,bank M i e⟩ ⟨0,bank (Function.update M i 0) (i+1) e⟩ 4 := by
  let T := Function.update M i 0
  have test : Next w program ⟨0,bank M i e⟩ ⟨1,bank M i e⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 4) rfl,if_neg (show ¬(Cond.eq 2 3).Holds (bank M i e) from h.ne)]
  have save : Next w program ⟨1,bank M i e⟩ ⟨2,bank T i e⟩ :=
    step_op (s := ⟨1,bank M i e⟩) (o := .store 2 0) rfl rfl
  have advance : Next w program ⟨2,bank T i e⟩ ⟨3,bank T (i+1) e⟩ := by
    refine step_op (s := ⟨2,bank T i e⟩) (o := .bin .add 2 2 1) rfl ?_
    change Data.put w (bank T i e) 2 (i+1) = _
    rw [Data.put_of_fits (hw.of_le h)]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  exact .head _ _ _ _ test (.head _ _ _ _ save
    (.head _ _ _ _ advance (.single (step_jump (t := 0) rfl))))

private theorem loop (M : Mem) (n : ℕ) (h : i+n = e) (hw : Fits w e) :
    ∃ N, Runs w program ⟨0,bank M i e⟩ ⟨4,bank N e e⟩ (4*n+1) ∧
      WritesIn M N i e ∧ ∀ j, i ≤ j → j < e → N j = 0 := by
  induction n generalizing i M with
  | zero =>
    simp only [Nat.add_zero] at h
    subst i
    refine ⟨M,.single ?_,fun _ _ => rfl,by intro _ _ _; omega⟩
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 4) rfl,if_pos (by rfl)]
  | succ n ih =>
    obtain ⟨N,go,f,z⟩ := ih (Function.update M i 0) (i := i+1) (by omega)
    refine ⟨N,?_,?_,?_⟩
    · rw [show 4*(n+1)+1 = 4+(4*n+1) by omega]
      exact (next (by omega) hw).trans go
    · intro j l
      rw [f j (by omega),Function.update_of_ne (by omega)]
    · intro j l r
      by_cases h : j = i
      · subst j; rw [f i (.inl (by omega)),Function.update_self]
      exact z j (by omega) r

def cost (n : ℕ) := 4*(n+1)+2

structure Cleared (w i n : ℕ) (M N : Mem) : Prop where
  words : Words w N
  frame : WritesIn M N i (i+n+1)
  zero : ∀ j, j ≤ n → N (i+j) = 0
  trace : Runs w program ⟨0,bank M i (i+n+1)⟩ ⟨4,bank N (i+n+1) (i+n+1)⟩ (4*(n+1)+1)
  halt : run w program (cost n) ⟨0,bank M i (i+n+1)⟩ = some (0,cost n)

theorem execute (hm : Words w M) (hw : Fits w (i+n+1)) :
    ∃ N, Cleared w i n M N := by
  obtain ⟨N,go,f,z⟩ := loop M (n+1) (i := i) (by omega) hw
  have start : (bank M i (i+n+1)).Bounded w := by
    refine ⟨?_,hm⟩
    intro r
    have hi : Fits w i := hw.of_le (by omega)
    have h1 : Fits w 1 := hw.of_le (by omega)
    fin_cases r <;> first | exact fits_zero _ | exact h1 | exact hi | exact hw
  have h : step w program ⟨4,bank N (i+n+1) (i+n+1)⟩ = .halt 0 :=
    step_halt (s := ⟨4,bank N (i+n+1) (i+n+1)⟩) (i := 0) rfl
  exact ⟨N,(go.bounded start).2,f,fun j hj => z _ (by omega) (by omega),go,
    (Executes.of_runs go (Executes.halt h)).run_eq⟩

end DFVS.Flat.MedianClear
