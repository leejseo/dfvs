import BackReturn

/-! # Setting up the restoration registers -/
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

structure Input (x : Data R) (q k n m K : ℕ) : Prop where
  cap : x.regs 48 = q
  budget : x.regs 49 = k
  count : x.regs 50 = n
  globalK : x.regs 51 = K
  bits : x.regs 52 = width q
  arcs : x.regs 46 = m

structure Setup (x : Data R) (q k n m len K : ℕ) : Prop extends Info x q k n len where
  globalK : x.regs 51 = K
  trial : x.regs 54 = 0
  diag : x.regs 21 = 8*q
  arcs : x.regs 22 = 8*q+2*n
  mask : x.regs 23 = 7*q
  base : x.regs 24 = Restoration.base q
  first : x.regs 25 = Restoration.base q+1
  last : x.regs 26 = 8*q+2*n+2*m

theorem Setup.frame (c : Setup x q k n m len K) (f : Unchanged x y) :
    Setup y q k n m len K := by
  rcases c with ⟨a,b,d,e,g,l,r,s,t⟩
  refine ⟨a.change ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i b => f i (by omega) (by omega)
  all_goals rw [f _ (by decide) (by decide)]; assumption

def constants : List (Arg R) := [
  .const 53 0,.const 54 0,.const 60 0,.const 61 1,
  .bin .add 59 48 48,.bin .add 63 59 48,.bin .add 59 59 61,
  .const 62 10,.bin .mul 62 62 48,.const 21 8,.bin .mul 21 21 48,
  .bin .add 22 50 50,.bin .add 22 21 22,.const 23 7,.bin .mul 23 23 48,
  .bin .mul 24 48 48,.const 25 43,.bin .mul 24 25 24,.bin .add 25 24 61,
  .bin .add 26 46 46,.bin .add 26 22 26]

set_option maxHeartbeats 1500000 in
theorem init (h : Input x q k d.vs.length d.es.length K) (hv : d.vol ≤ q) :
    ∃ y, (Segment.assignments constants).RunsTo (width q+1) x y 21 ∧
      Setup y q k d.vs.length d.es.length 0 K ∧ y.mem = x.mem := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := (WorkTransfer.room hq).mono (Nat.le_succ _)
  have big := (Isolate.room (b:=base q) hq (Nat.zero_le _) (by unfold base; omega)).mono
    (Nat.le_succ _)
  unfold Indexed.Data.vol at hv
  have sq := Nat.mul_pos hq hq
  simp only [base,Isolate.stride,Nat.zero_add,one_mul] at big
  have ok : Arg.Safe (width q+1) x constants := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,constants,Function.update,
      h.cap,h.count,h.arcs]
    repeat' first | constructor | exact hi.of_le (by omega) | exact big.of_le (by omega)
  refine ⟨_,Segment.assign ok,⟨⟨h.cap,h.budget,h.count,h.bits,rfl,?_,rfl,rfl,?_,?_⟩,
    h.globalK,rfl,?_,?_,?_,?_,?_,?_⟩,Arg.mem _ _⟩
  all_goals
    simp [Arg.eval,Arg.assign,Arg.dest,Arg.value,constants,Function.update,h.cap,h.count,
      h.arcs,Isolate.stride,base]
    <;> omega

end DFVS.Flat.Back
