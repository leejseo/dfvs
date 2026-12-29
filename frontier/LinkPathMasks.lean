import LinkPathSweep

/-! # Sparse mask loading as linked workers -/
namespace DFVS.Flat.LinkPath
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc copyArgs copy copyTime)
open Pivot (base)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {A : Mask V}
  {q k j s t b : ℕ} {y z : Data 48} {N : Mem}

/-- The input and output bank numbers denote multiples of q. -/
theorem scatter (h : Loc y d q k j) (hv : d.vol ≤ q) (words : Words (width q) y.mem)
    (hs : s ≤ 23) (ht : t ≤ 7)
    (c : CutLoad.Copy q y.mem N key d A (s*q) (t*q)) :
    ∃ z, (copy s t).RunsTo (width q) y z (copyTime d) ∧ Loc z d q k j ∧
      Words (width q) z.mem ∧ z.mem = N := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := NetMasks.room hq
  have ls := Nat.mul_le_mul_right q hs
  have lt := Nat.mul_le_mul_right q ht
  have ok : Arg.Safe (width q) y (copyArgs s t) := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,copyArgs,Function.update,h.volume]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := Scatter.entry y.mem d (8*q) (s*q) (t*q)
  have hx : x.data.Bounded (width q) := by
    refine ⟨?_,words⟩
    intro r
    unfold Indexed.Data.vol at hv
    fin_cases r <;> apply hi.of_le <;> simp [x,Scatter.entry,Scatter.bank] <;> omega
  have reg (r : Fin 8) :
      (Arg.eval y (copyArgs s t)).regs ((Layout.low (by decide : 8+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,Scatter.entry,Scatter.bank,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,copyArgs,Function.update,h.volume,h.diag,h.arcpos]
  obtain ⟨m,go,mem,val⟩ := c.trace
  have stop : step (width q) Scatter.program ⟨9,m⟩ = .halt 1 := by
    rw [step_halt (s := ⟨9,m⟩) (i := 0) rfl]; exact congrArg Outcome.halt val
  obtain ⟨z,run,_,hm,fr⟩ := Link.native (limit := 26) (by decide : 8+2 ≤ 48) (by decide)
    (by simp [copyArgs,Arg.dest]) Scatter.fixed.2.2 ok hx reg rfl rfl go stop 0
  have eq : z.mem = N := hm.trans mem
  rw [Link.ticks,show (copyArgs s t).length = 11 from rfl,show 11+2*(9*d.vs.length+1+1)+2 =
    copyTime d by unfold copyTime; omega] at run
  exact ⟨z,run,h.frame (by decide) fr,eq.symm ▸ c.fits words (hi.of_le (by omega)),eq⟩

def minusArgs (s t b : ℕ) : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 28,.copy 3 31,.const 4 s,.bin .mul 4 4 27,
  .const 5 t,.bin .mul 5 5 27,.const 6 b,.bin .mul 6 6 27,.const 7 0,.const 8 0,
  .const 9 0,.const 10 0,.const 11 0,.const 12 0]

def minus (s t b : ℕ) := Link.call (Layout.low (by decide : 12+2 ≤ 48))
    (minusArgs s t b) (Gates.program .diff) 0 0

theorem minus_good (s t b : ℕ) : (minus s t b).Good :=
  Link.call_good _ _ (Gates.fixed .diff).2 _ _

def minusTime (d : Indexed.Data V) := 30*d.vs.length+22

theorem diff (h : Loc y d q k j) (hv : d.vol ≤ q) (hs : s ≤ 23) (ht : t ≤ 23) (hb : b ≤ 7)
    (c : MaskLoad.Minus q y.mem N d (s*q) (t*q) (b*q)) :
    ∃ z, (minus s t b).RunsTo (width q) y z (minusTime d) ∧ Loc z d q k j ∧
      Words (width q) z.mem ∧ z.mem = N := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := NetMasks.room hq
  have ls := Nat.mul_le_mul_right q hs
  have lt := Nat.mul_le_mul_right q ht
  have lb := Nat.mul_le_mul_right q hb
  have ok : Arg.Safe (width q) y (minusArgs s t b) := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,minusArgs,Function.update,h.volume]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := MaskLoad.entry y.mem q d (s*q) (t*q) (b*q)
  have reg (r : Fin 12) :
      (Arg.eval y (minusArgs s t b)).regs ((Layout.low (by decide : 12+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,MaskLoad.entry,Gates.Bank.data,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,minusArgs,Function.update,h.volume,h.diag,h.arcpos]
  obtain ⟨m,go,mem,stop⟩ := c.trace
  obtain ⟨z,run,_,hm,fr⟩ := Link.native (limit := 26) (by decide : 12+2 ≤ 48) (by decide)
    (by simp [minusArgs,Arg.dest]) (Gates.fixed .diff).2.2 ok c.start reg rfl rfl go stop 0
  rw [Link.ticks,show (minusArgs s t b).length = 16 from rfl,show 16+2*(15*d.vs.length+1+1)+2 =
    minusTime d by unfold minusTime; omega] at run
  refine ⟨z,run,h.frame (by decide) fr,?_,hm.trans mem⟩
  rw [hm]
  exact (go.bounded c.start).2

end DFVS.Flat.LinkPath
