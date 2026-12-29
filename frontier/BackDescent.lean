import BackHeader

/-! # The descent through all isolated graphs -/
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

def descendArgs : List (Arg R) := [
  .const 0 1,.copy 1 62,.bin .add 2 62 53,.copy 3 24,.copy 4 59,
  .const 5 0,.const 6 0,.const 7 0,.const 8 0,.const 9 0,.const 10 0,.const 11 0]

def descend := Link.call (Layout.low (by decide : 11+2 ≤ R)) descendArgs Isolate.program 0 47

theorem descent_good : descend.Good := Link.call_good _ _ Isolate.fixed.2 _ _

theorem saveGraphs [DecidableEq V] (s : Setup x q k d.vs.length d.es.length L.length K)
    (mem : x.mem = pair (width q) M A) (hm : Words (width q) M) (hv : d.vol ≤ q)
    (hl : L.length ≤ q)
    (a : Isolate.Descent (width q) M N key d L (10*q) (base q) (Isolate.stride q)) :
    ∃ y t, descend.RunsTo (width q+1) x y t ∧
      y.mem = pair (width q) N A ∧ Setup y q k d.vs.length d.es.length L.length K ∧
      t ≤ 2*Isolate.cost d L+14 := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have span := Isolate.room (b:=base q) hq hl (by unfold base; omega)
  have hb := (WorkTransfer.room hq).mono (Nat.le_succ _)
  have ok : Arg.Safe (width q+1) x descendArgs := by
    have f := hb.of_le (show 10*q+L.length ≤ 14*q by omega)
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,descendArgs,Function.update,
      s.start,s.size,f,fits_one,fits_zero]
  have e : 10*q+L.length ≤ base q := by
    have := Nat.le_mul_of_pos_left q hq
    unfold base
    omega
  have hx := Isolate.bounded hm e (by unfold Isolate.stride; omega) span (.refl _)
  have reg (i : Fin 11) :
      (Arg.eval x descendArgs).regs ((Layout.low (by decide : 11+2 ≤ R)).reg i) =
        (Isolate.entry M (10*q) L.length (base q) (Isolate.stride q)).data.regs i := by
    fin_cases i <;> first | rfl | simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,descendArgs,
      Function.update,s.start,s.size,s.base,s.stride,Layout.low,
      Isolate.entry,Isolate.Bank.data,Fin.ext_iff,R]
  obtain ⟨z,t,r,le,out,_⟩ := a.trace
  obtain ⟨y,go,m,_,f⟩ := bank (out:=47) (by decide) (by decide) (by decide) (by decide)
    Isolate.fixed.2.2 ok mem hx reg rfl r (step_halt (i:=3) rfl)
  change y.mem = pair _ z.mem A at m
  rw [out] at m
  refine ⟨y,_,go,m,s.frame f,?_⟩
  rw [Link.ticks,show descendArgs.length = 12 from rfl]
  omega

def archive := Segment.choose (.eq 53 60) empty (startArchive.seq descend)

theorem archive_fixed : archive.Good :=
  .choose _ (Segment.assignments_good _) (archive_good.seq descent_good)

end DFVS.Flat.Back
