import BackLoop

/-! # Decreasing the two cursors and rotating the banks -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg)
open Relocate (Code)
open Slots (width)
open Restoration (other)
open Ascent (slot)
variable {pc q k n len j i h : ℕ} {Q : Code R} {x y : Data R}

theorem Info.change (c : Info x q k n len)
    (f : ∀ i : Fin R, (48 ≤ i.val ∧ i.val ≤ 53 ∨ 59 ≤ i.val) → y.regs i = x.regs i) :
    Info y q k n len := by
  rcases c with ⟨a,b,d,e,g,l,r,s,t,u⟩
  constructor <;> rw [f _ (by decide)] <;> assumption

theorem backward (f : Loop Q pc) (c : Cursor x q k n len j (i+1) h)
    (hi : i+1 ≤ q) :
    ∃ y, Runs (width q+1) Q ⟨pc,x⟩ ⟨pc+3,y⟩ 3 ∧
      Cursor y q k n len j i h ∧ y.mem = x.mem ∧ y.regs 51 = x.regs 51 := by
  have hq : 0 < q := by omega
  obtain ⟨hs,hb⟩ := Ascent.room hq (show i ≤ q by omega)
  have e : slot q (i+1)-Isolate.stride q = slot q i := by
    unfold slot; rw [Nat.succ_mul]; omega
  have ptr : 10*q+(i+1)-1 = 10*q+i := by omega
  have ok : Arg.Safe (width q+1) x retreat := by
    simp [Arg.Safe,Arg.safe,Arg.assign,Arg.dest,Arg.value,retreat,Function.update,c.ptr,
      c.one,c.archive,c.stride,e,ptr]
    exact ⟨(hb.of_le (by omega)).mono (by omega),hs.mono (by omega)⟩
  have go : Next (width q+1) Q ⟨pc,x⟩ ⟨pc+1,x⟩ := by
    have fail : ¬(Cond.eq 55 62).Holds x := by
      change x.regs 55 ≠ x.regs 62; rw [c.ptr,c.start]; omega
    unfold Next
    rw [step_branch f.test,if_neg fail]
  have r : Runs (width q+1) Q ⟨pc,x⟩ ⟨pc+1+retreat.length,Arg.eval x retreat⟩
      (retreat.length+1) := (Arg.run f.dec ok).head _ _ _ _ go
  refine ⟨_,r,⟨c.toInfo.change ?_,c.trial,?_,?_,c.input,c.dest⟩,rfl,rfl⟩
  · intro u hu
    apply Arg.away
    simp [retreat,Arg.dest,Fin.ext_iff,R]
    omega
  · simp [Arg.eval,Arg.assign,Arg.dest,Arg.value,retreat,Function.update,c.ptr,c.one,ptr]
  · simp [Arg.eval,Arg.assign,Arg.dest,Arg.value,retreat,Function.update,c.archive,c.stride,e]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
theorem forward (f : Loop Q pc) (c : Cursor x q k n len j i h)
    (hq : 0 < q) (bit : x.regs 47 = 1) :
    ∃ y, Runs (width q+1) Q ⟨after pc,x⟩ ⟨pc,y⟩ 4 ∧
      Cursor y q k n len j i (other q h) ∧ y.mem = x.mem ∧
      y.regs 47 = 1 ∧ y.regs 51 = x.regs 51 := by
  have hb := (WorkTransfer.room hq).mono (Nat.le_succ _)
  have e : 3*q-other q h = other q (other q h) := by
    unfold other; split_ifs <;> omega
  have ok : Arg.Safe (width q+1) x rotate := by
    simp [Arg.Safe,Arg.safe,Arg.assign,Arg.dest,Arg.value,rotate,Function.update,c.sum,c.dest]
    exact hb.of_le (by omega)
  have go : Next (width q+1) Q ⟨after pc,x⟩ ⟨after pc+1,x⟩ := by
    have fail : ¬(Cond.eq 47 60).Holds x := by
      change x.regs 47 ≠ x.regs 60; rw [bit,c.zero]; decide
    unfold Next
    rw [step_branch f.stop,if_neg fail]
  have r := (show Runs _ _ _ _ 1 from .single go).trans (Arg.run f.swap ok)
  have jmp : Next (width q+1) Q ⟨after pc+3,Arg.eval x rotate⟩ ⟨pc,Arg.eval x rotate⟩ :=
    step_jump f.jump
  refine ⟨_,r.trans (.single jmp),⟨c.toInfo.change ?_,c.trial,c.ptr,c.archive,c.dest,?_⟩,
    rfl,bit,rfl⟩
  · intro u hu
    apply Arg.away
    simp [rotate,Arg.dest,Fin.ext_iff,R]
    omega
  · simp [Arg.eval,Arg.assign,Arg.dest,Arg.value,rotate,Function.update,c.dest,c.sum,e]

end DFVS.Flat.Back
