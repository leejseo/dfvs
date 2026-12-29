import BackClear

/-! # Listing the vertices to be reinserted -/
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

def listArgs : List (Arg R) := [
  .const 0 0,.const 1 1,.copy 2 21,.copy 3 22,.copy 4 23,.copy 5 62,
  .const 6 0,.const 7 0,.const 8 0,.const 9 0,.const 10 0,.const 11 0,.const 12 0,.const 13 0]

def listing := Link.call (Layout.low (by decide : 13+2 ≤ R)) listArgs Reinsert.program 0 47

theorem listing_good : listing.Good := Link.call_good _ _ Reinsert.fixed.2 _ _

theorem extract (s : Setup x q k d.vs.length d.es.length 0 K)
    (mem : x.mem = pair (width q) M A) (hm : Words (width q) M) (hv : d.vol ≤ q)
    (a : Reinsert.Extracted (width q) M N key d W (8*q) (7*q) (10*q)) :
    ∃ y, listing.RunsTo (width q+1) x y (2*Reinsert.listTime d W+16) ∧
      y.mem = pair (width q) N A ∧ Setup y q k d.vs.length d.es.length 0 K ∧
      y.regs 47 = 10*q+(d.list W).val.length := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw := WorkTransfer.room hq
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q+1) x listArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,listArgs,fits_one,fits_zero]
  have hx := Reinsert.list_bounded (i:=8*q) (h:=7*q) (d:=d) (p:=10*q) hm
    (hw.of_le (by omega)) (hw.of_le (by omega)) (by omega) (hw.of_le (by omega)) (.refl _)
  have reg (i : Fin 13) :
      (Arg.eval x listArgs).regs ((Layout.low (by decide : 13+2 ≤ R)).reg i) =
        (Reinsert.listEntry M d (8*q) (7*q) (10*q)).data.regs i := by
    fin_cases i <;> first | rfl | simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,listArgs,
      Function.update,s.diag,s.arcs,s.mask,s.start,Layout.low,Reinsert.listEntry,
      Reinsert.Bank.data,Fin.ext_iff,R]
  obtain ⟨u,v,b,r⟩ := a.trace
  obtain ⟨y,go,m,out,f⟩ := bank (out:=47) (by decide) (by decide) (by decide) (by decide)
    Reinsert.fixed.2.2 ok mem hx reg rfl r (step_halt (i:=5) rfl)
  rw [Link.ticks,show listArgs.length = 14 from rfl,Nat.add_comm 14,Nat.add_assoc] at go
  refine ⟨y,go,m,s.frame f,?_⟩
  rw [out]; simp only [Reinsert.Bank.data,Reinsert.keys,List.length_map]; rfl

def saveLength : List (Arg R) := [.bin .sub 53 47 62]

theorem save (s : Setup x q k n m 0 K) (hq : 0 < q)
    (h : x.regs 47 = 10*q+len) (l : len ≤ q) :
    ∃ y, (Segment.assignments saveLength).RunsTo (width q+1) x y 1 ∧ y.mem = x.mem ∧
      Setup y q k n m len K := by
  have hw := ((WorkTransfer.room hq).of_le (show len ≤ 14*q by omega)).mono (Nat.le_succ _)
  have ok : Arg.Safe (width q+1) x saveLength := by
    simp [Arg.Safe,Arg.safe,Arg.value,saveLength,h,s.start,hw]
  refine ⟨_,Segment.assign ok,rfl,⟨⟨s.cap,s.budget,s.count,s.bits,?_,s.stride,s.zero,
    s.one,s.start,s.sum⟩,s.globalK,s.trial,s.diag,s.arcs,s.mask,s.base,s.first,s.last⟩⟩
  simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,Function.update,saveLength,h,s.start]

end DFVS.Flat.Back
