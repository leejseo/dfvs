import TicketLoop

/-! # Initializing the two outer maxima directly from h and b -/
namespace DFVS.Flat.OuterInit
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words)
open TicketDigits (outerDigits)

def program : Program .standard 5 := [
  .op (.bin .shiftLeft 4 0 1), .op (.bin .sub 4 4 0), .op (.store 3 4),
  .op (.bin .add 1 1 2), .op (.bin .add 3 3 0),
  .op (.bin .shiftLeft 4 0 1), .op (.bin .sub 4 4 0), .op (.store 3 4),
  .halt 3]

theorem fixed : program.length = 9 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def bank (M : Mem) (h b i x : ℕ) : Data 5 := ⟨![1,h,b,i,x],M⟩
def entry (M : Mem) (h b i : ℕ) : State 5 := ⟨0,bank M h b i 0⟩
def output (M : Mem) (h b i : ℕ) :=
  Function.update (Function.update M i (2^h-1)) (i+1) (2^(h+b)-1)

variable {w i h b x : ℕ} {M N : Mem}

private theorem set4 (v : ℕ) : (bank M h b i x).set 4 v = bank M h b i v := by
  refine Data.ext ?_ rfl
  funext a; fin_cases a <;> rfl

theorem run_init (ha : Fits w (2^(h+b))) (hi : Fits w (i+1)) :
    Runs w program (entry M h b i) ⟨8,bank (output M h b i) (h+b) b (i+1) (2^(h+b)-1)⟩ 8 := by
  let U := Function.update M i (2^h-1)
  have h₀ : Fits w (2^h) := ha.of_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h₁ : Next w program (entry M h b i) ⟨1,bank M h b i (2^h)⟩ := by
    refine step_op (s := entry M h b i) (o := .bin .shiftLeft 4 0 1) rfl ?_
    change (bank M h b i 0).put w 4 (1 <<< h) = _
    rw [show 1 <<< h = 2^h from RamTicket.power_eq _,Data.put_of_fits h₀,set4]
  have h₂ : Next w program ⟨1,bank M h b i (2^h)⟩ ⟨2,bank M h b i (2^h-1)⟩ := by
    refine step_op (s := ⟨1,bank M h b i (2^h)⟩) (o := .bin .sub 4 4 0) rfl ?_
    change (bank M h b i (2^h)).put w 4 (2^h-1) = _
    rw [Data.put_of_fits (h₀.of_le (Nat.sub_le _ _)),set4]
  have h₃ : Next w program ⟨2,bank M h b i (2^h-1)⟩ ⟨3,bank U h b i (2^h-1)⟩ :=
    step_op (s := ⟨2,bank M h b i (2^h-1)⟩) (o := .store 3 4) rfl rfl
  have h₄ : Next w program ⟨3,bank U h b i (2^h-1)⟩ ⟨4,bank U (h+b) b i (2^h-1)⟩ := by
    refine step_op (s := ⟨3,bank U h b i (2^h-1)⟩) (o := .bin .add 1 1 2) rfl ?_
    change (bank U h b i (2^h-1)).put w 1 (h+b) = _
    rw [Data.put_of_fits (ha.of_le Nat.lt_two_pow_self.le)]
    refine congrArg some (Data.ext ?_ rfl)
    funext a; fin_cases a <;> rfl
  have h₅ : Next w program ⟨4,bank U (h+b) b i (2^h-1)⟩
      ⟨5,bank U (h+b) b (i+1) (2^h-1)⟩ := by
    refine step_op (s := ⟨4,bank U (h+b) b i (2^h-1)⟩) (o := .bin .add 3 3 0) rfl ?_
    change (bank U (h+b) b i (2^h-1)).put w 3 (i+1) = _
    rw [Data.put_of_fits hi]
    refine congrArg some (Data.ext ?_ rfl)
    funext a; fin_cases a <;> rfl
  have h₆ : Next w program ⟨5,bank U (h+b) b (i+1) (2^h-1)⟩
      ⟨6,bank U (h+b) b (i+1) (2^(h+b))⟩ := by
    refine step_op (s := ⟨5,bank U (h+b) b (i+1) (2^h-1)⟩) (o := .bin .shiftLeft 4 0 1) rfl ?_
    change (bank U (h+b) b (i+1) (2^h-1)).put w 4 (1 <<< (h+b)) = _
    rw [show 1 <<< (h+b) = 2^(h+b) from RamTicket.power_eq _,Data.put_of_fits ha,set4]
  have h₇ : Next w program ⟨6,bank U (h+b) b (i+1) (2^(h+b))⟩
      ⟨7,bank U (h+b) b (i+1) (2^(h+b)-1)⟩ := by
    refine step_op (s := ⟨6,bank U (h+b) b (i+1) (2^(h+b))⟩) (o := .bin .sub 4 4 0) rfl ?_
    change (bank U (h+b) b (i+1) (2^(h+b))).put w 4 (2^(h+b)-1) = _
    rw [Data.put_of_fits (ha.of_le (Nat.sub_le _ _)),set4]
  exact .head _ _ _ _ h₁ (.head _ _ _ _ h₂ (.head _ _ _ _ h₃ (.head _ _ _ _ h₄
    (.head _ _ _ _ h₅ (.head _ _ _ _ h₆ (.head _ _ _ _ h₇
      (.single (step_op (s := ⟨7,bank U (h+b) b (i+1) (2^(h+b)-1)⟩)
        (o := .store 3 4) rfl rfl))))))))

structure Initialized (w i h b : ℕ) (M N : Mem) : Prop where
  initial : (entry M h b i).data.Bounded w
  records : Induce.Writes M i (outerDigits h b).maxima N
  trace : Runs w program (entry M h b i) ⟨8,bank N (h+b) b (i+1) (2^(h+b)-1)⟩ 8

theorem Initialized.halt (tr : Initialized w i h b M N) :
    run w program 9 (entry M h b i) = some (i+1,9) :=
  (Executes.of_runs tr.trace (Executes.halt (step_halt (i := 3) rfl))).run_eq

theorem execute (hw : RamTicket.wordBits h b ≤ w)
    (old : MixedFeed.Loaded w i M N (outerDigits h b).maxima) :
    Initialized w i h b M N := by
  have hf : Fits w (i+2) := old.initial.1 2
  have hp := (RamTicket.counter_fits h b).2.1
  rw [RamTicket.power_eq] at hp
  have ha : Fits w (2^(h+b)) := Fits.mono hp hw
  have hsum := ha.of_le Nat.lt_two_pow_self.le
  refine ⟨⟨?_,old.initial.2⟩,old.writes,?_⟩
  · intro r
    fin_cases r
    · exact hf.of_le (by omega : 1 ≤ i+2)
    · exact hsum.of_le (Nat.le_add_right h b)
    · exact hsum.of_le (Nat.le_add_left b h)
    · exact hf.of_le (Nat.le_add_right i 2)
    exact fits_zero _
  have he : output M h b i = N := by
    have recs := old.writes
    rw [TicketDigits.outer_maxima] at recs
    obtain ⟨l,r,_⟩ := (Block.holdsList_cons_iff.mp recs.held).imp_right Block.holdsList_cons_iff.mp
    funext z
    by_cases a : z = i+1
    · subst z; simp [output,r]
    by_cases c : z = i
    · subst z; simp [output,l]
    rw [output,Function.update_of_ne a,Function.update_of_ne c,recs.away]
    simp only [List.length_cons,List.length_nil]
    omega
  rw [← he]
  exact run_init ha (hf.of_le (by omega))

end DFVS.Flat.OuterInit
