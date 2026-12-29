import BackSetup

/-! # Clearing the live keys before descent -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Layout Segment At)
open Relocate (Code)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
open Restoration (base)
variable {V : Type} {d : Indexed.Data V} {q k n m len pc K : ℕ}
    {key : V → ℕ} {x y z : Data R} {M N T A : Mem} {W : Mask V} {L : List V}

open Restoration (clearProgram cleared Cleared)
open private clearing from Restoration

def resetArgs : List (Arg R) := [
  .const 0 0,.const 1 2,.copy 2 21,.copy 3 22,.const 4 0,.const 5 0]

def reset := Link.call (Layout.low (by decide : 5+2 ≤ R)) resetArgs clearProgram 0 47

theorem reset_good : reset.Good := by
  apply Link.call_good
  simp [Link.Fixed,clearProgram,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,
    Instr.ReadsWidth,Op.ReadsWidth,Op.bin]

theorem clear (s : Setup x q k d.vs.length d.es.length 0 K)
    (mem : x.mem = pair (width q) M A) (hm : Words (width q) M) (hv : d.vol ≤ q)
    (a : Cleared q M N key d) :
    ∃ y, reset.RunsTo (width q+1) x y (2*(5*d.vs.length+2)+8) ∧
      y.mem = pair (width q) N A ∧ Setup y q k d.vs.length d.es.length 0 K := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have h₂ := ((WorkTransfer.room hq).of_le (show 2 ≤ 14*q by omega)).mono (Nat.le_succ _)
  have ok : Arg.Safe (width q+1) x resetArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,resetArgs,h₂,fits_zero]
  have hx := Restoration.clear_bounded hm hv (.refl _)
  have no : ¬clearProgram.ReadsWidth := by
    simp [clearProgram,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth,Op.bin]
  have reg (i : Fin 5) :
      (Arg.eval x resetArgs).regs ((Layout.low (by decide : 5+2 ≤ R)).reg i) =
        (cleared M q d).regs i := by
    fin_cases i <;> first | rfl | simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,resetArgs,
      Function.update,s.diag,s.arcs,Layout.low,cleared,clearing,Fin.ext_iff,R]
  obtain ⟨t,r,e,stop⟩ := a.trace
  obtain ⟨y,go,m,_,f⟩ := bank (out:=47) (by decide) (by decide) (by decide) (by decide)
    no ok mem hx reg rfl r stop
  change y.mem = pair _ t.mem A at m
  rw [e] at m
  rw [Link.ticks,show resetArgs.length = 6 from rfl,Nat.add_comm 6,Nat.add_assoc] at go
  exact ⟨y,go,m,s.frame f⟩

end DFVS.Flat.Back
