import LinkIterate

/-! # Extracting the actual list of keys before a compression -/
namespace DFVS.Flat.LinkCarry
open Cslib.WordRAM
open Link (Arg Layout Segment)
open LinkTrial (Input Header lower)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask)
variable {V : Type} {d : Indexed.Data V} {q i j g : ℕ} {M N A : Mem}
    {y : Data 48} {key : V → ℕ} {W : Mask V}

def listArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 29,.copy 3 30,.copy 4 26,
  .const 5 4,.bin .mul 5 5 21,.const 6 0,.const 7 0,.const 8 0,
  .const 9 0,.const 10 0,.const 11 0,.const 12 0,.const 13 0]

def scanLayout := Layout.low (by decide : 13+2 ≤ 48)
def extract := Link.call scanLayout listArgs Reinsert.program 0 37

theorem extract_good : extract.Good := Link.call_good _ _ Reinsert.fixed.2 _ _

theorem listView (h : Header y d q i g j) (mem : y.mem = pair (width q) M A) :
    Link.View scanLayout (width q) 0 (Reinsert.listEntry M d (8*q) g (4*q)).data
      (Arg.eval y listArgs) := by
  refine ⟨?_,rfl,?_⟩
  · intro r
    fin_cases r <;> simp [scanLayout,Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,
      listArgs,Function.update,Reinsert.listEntry,Reinsert.Bank.data,h.diag,h.stop,h.cap,h.mask]
  · intro a ha
    rw [Nat.zero_add,Arg.mem,mem,WorkMemory.low ha]; rfl

theorem readList [DecidableEq V] [Fintype V] (h : Header y d q i g j) (mem : y.mem = pair (width q) M A)
    (hv : d.vol ≤ q) (r : GuessInput.Ready q key d W g M N) :
    ∃ z, extract.RunsTo (width q+1) y z (2*Reinsert.listTime d W+17) ∧
      z.mem = pair (width q) N A ∧ Header z d q i g j ∧
      z.regs 37 = 4*q+(d.vs.filter W).length := by
  obtain ⟨a,b,c,go⟩ := r.trace.trace
  have hx := r.bounded _ _ (.refl _)
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw := (WorkTransfer.room hq).mono (Nat.le_succ _)
  have ok : Arg.Safe (width q+1) y listArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,listArgs,Function.update,h.cap]
    repeat' first | constructor | exact hw.of_le (by omega)
  have rm : 0+2^width q ≤ 2^(width q+1) := by rw [pow_succ]; omega
  obtain ⟨z,run,u⟩ := Link.invoke rm Reinsert.fixed.2.2 ok hx (listView h mem) go
    (step_halt (i:=5) rfl) 37
  refine ⟨z,?_,lower u mem rfl,h.frame
    (LinkTrial.frame u (by decide) (by decide) (by decide) (by decide)),?_⟩
  · rw [Link.ticks,show listArgs.length = 15 by rfl,Nat.add_comm 15, Nat.add_assoc] at run
    exact run
  · rw [u.reg]
    simp [Reinsert.Bank.data,Reinsert.keys]

end DFVS.Flat.LinkCarry
