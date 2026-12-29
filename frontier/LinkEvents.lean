import LinkResidual

/-! # Reading, counting and thresholding the median events on a linked machine

The two nonzero parent tests and the rank load use physical addresses.
We reuse the dead node region for the histogram and pass the threshold
returned by the cumulative scan directly into the two bank writes.
-/
namespace DFVS.Flat.LinkEvents
open Cslib.WordRAM Cut.Net
open Link (Arg Layout Segment)
open Slots (Words width)
open Pivot (base)
open NetMedian (count)
open LinkBanks (Loc)
open LinkFlow (Keeps)
open Induce (Mem)
open Indexed (Mask)

variable {V : Type} {d : Indexed.Data V} {q k j : ℕ} {key : V → ℕ}
  {y z : Data 48} {N : Mem} {r : Node V → ℕ} {s t : Mask (Node V)} {a : V → ℕ}

def readArgs : List (Arg 48) := [
  .const 0 0,.const 1 2,.copy 2 28,.copy 3 31,.bin .mul 4 1 27,.const 5 3,.bin .add 5 29 5,
  .const 6 20,.bin .mul 6 6 27,.bin .add 6 34 6,
  .const 7 24,.bin .mul 7 7 27,.bin .add 7 34 7,
  .const 8 108,.bin .mul 8 8 27,.bin .add 8 34 8,
  .const 9 0,.const 10 0,.const 11 0,.const 12 0,.const 13 0]

def clearArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 34,.const 3 3,.bin .add 3 29 3,.bin .add 3 2 3,.const 4 0]

def fillArgs : List (Arg 48) := [
  .const 0 1,.copy 1 30,.copy 2 28,.const 3 2,.bin .mul 3 3 27,.copy 4 34,
  .const 5 2,.bin .add 5 29 5,.const 6 0,.const 7 0,.const 8 0,.const 9 0]

def scanArgs : List (Arg 48) := [
  .const 0 1,.const 1 0,.copy 2 34,.bin .sub 3 30 28,.const 4 2,.bin .div 3 3 4,
  .const 4 3,.bin .add 4 29 4,.const 5 0,.const 6 0,.const 7 0]

def pairArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.const 2 2,.copy 3 28,.copy 4 31,.bin .mul 5 2 27,.copy 6 27,
  .copy 7 24,.const 8 0,.const 9 0,.const 10 0,.const 11 0]

def readCall := Link.call (Layout.low (by decide : 13+2 ≤ 48)) readArgs MedianRead.program 0 0
def clearCall := Link.call (Layout.low (by decide : 4+2 ≤ 48)) clearArgs MedianClear.program 0 0
def fillCall := Link.call (Layout.low (by decide : 9+2 ≤ 48)) fillArgs MedianFill.program 0 0
def scanCall := Link.call (Layout.low (by decide : 7+2 ≤ 48)) scanArgs MedianScan.program 0 24
def pairCall := Link.call (Layout.low (by decide : 11+2 ≤ 48)) pairArgs MedianPair.program 0 0

def events := (((readCall.seq clearCall).seq fillCall).seq scanCall).seq pairCall

theorem good : events.Good := by
  have a : readCall.Good := Link.call_good _ _ MedianRead.fixed.2 _ _
  have b : clearCall.Good := Link.call_good _ _ MedianClear.fixed.2 _ _
  have c : fillCall.Good := Link.call_good _ _ MedianFill.fixed.2 _ _
  have d : scanCall.Good := Link.call_good _ _ MedianScan.fixed.2 _ _
  have e : pairCall.Good := Link.call_good _ _ MedianPair.fixed.2 _ _
  exact (((a.seq b).seq c).seq d).seq e

set_option maxHeartbeats 850000 in
theorem read (u : Loc y d q k j) (hv : d.vol ≤ q)
    (h : MedianRead.Stored (width q) q (count d) (base q+20*q) (base q+24*q)
      (base q+48*q+6*(10*q)) y.mem N key d r s t) :
    ∃ z, readCall.RunsTo (width q) y z (23+2*MedianRead.cost d) ∧
      z.mem = N ∧ Keeps y z := by
  have hi : Fits (width q) (base q+180*q) := NetMasks.room (lt_of_lt_of_le (Nat.succ_pos _) hv)
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q) y readArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,readArgs,Function.update,u.volume,u.base,
      u.size,u.diag]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := MedianRead.entry y.mem q (count d) (base q+20*q) (base q+24*q) (base q+48*q+6*(10*q)) d
  have reg (i : Fin 13) :
      (Arg.eval y readArgs).regs ((Layout.low (by decide : 13+2 ≤ 48)).reg i) = x.data.regs i := by
    fin_cases i <;> first | rfl | simp [x,MedianRead.entry,MedianRead.Bank.data,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,readArgs,Function.update,u.volume,u.diag,u.arcpos,u.size,
      u.base,count] <;> omega
  obtain ⟨b,go,mem⟩ := h.trace
  have stop : step (width q) MedianRead.program ⟨21,b.data⟩ = .halt 0 :=
    step_halt (s := ⟨21,b.data⟩) (i := 0) rfl
  obtain ⟨z,run,_,eq,fr⟩ := Link.native (limit := 26) (by decide : 13+2 ≤ 48) (by decide)
    (by simp [readArgs,Arg.dest]) MedianRead.fixed.2.2 ok h.initial reg rfl rfl go stop 0
  rw [Link.ticks,show readArgs.length = 21 from rfl,show 21+2*(17*d.vs.length+1+1)+2 =
    23+2*MedianRead.cost d by unfold MedianRead.cost; omega] at run
  exact ⟨z,run,eq.trans mem,fun i h => fr i h (by omega)⟩

set_option maxHeartbeats 850000 in
theorem clear (u : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (h : MedianClear.Cleared (width q) (base q) (count d) y.mem N) :
    ∃ z, clearCall.RunsTo (width q) y z (9+2*MedianClear.cost (count d)) ∧
      z.mem = N ∧ Keeps y z := by
  have hi : Fits (width q) (base q+180*q) := NetMasks.room (lt_of_lt_of_le (Nat.succ_pos _) hv)
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q) y clearArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,clearArgs,Function.update,u.base,
      u.size]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := MedianClear.bank y.mem (base q) (base q+count d+1)
  let e := base q+count d+1
  have hx : x.Bounded (width q) := by
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> apply hi.of_le <;> simp [x,MedianClear.bank,count] <;> omega
  have reg (i : Fin 4) :
      (Arg.eval y clearArgs).regs ((Layout.low (by decide : 4+2 ≤ 48)).reg i) = x.regs i := by
    fin_cases i <;> first | rfl | simp [x,MedianClear.bank,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,clearArgs,Function.update,u.size,
      u.base,count] <;> omega
  have stop : step (width q) MedianClear.program ⟨4,MedianClear.bank N e e⟩ = .halt 0 :=
    step_halt (s := ⟨4,MedianClear.bank N e e⟩) (i := 0) rfl
  obtain ⟨z,run,_,eq,fr⟩ := Link.native (limit := 26) (by decide : 4+2 ≤ 48) (by decide)
    (by simp [clearArgs,Arg.dest]) MedianClear.fixed.2.2 ok hx reg rfl rfl h.trace stop 0
  rw [Link.ticks,show clearArgs.length = 7 from rfl,show 7+2*(4*(count d+1)+1+1)+2 =
    9+2*MedianClear.cost (count d) by unfold MedianClear.cost; omega] at run
  exact ⟨z,run,eq,fun i h => fr i h (by omega)⟩

set_option maxHeartbeats 850000 in
theorem fill (u : Loc y d q k j) (hv : d.vol ≤ q)
    (h : MedianFill.Filled (width q) q (base q) (count d) (2*q) y.mem N key d a) :
    ∃ z t, fillCall.RunsTo (width q) y z t ∧ t ≤ 14+2*MedianFill.cost d ∧
      z.mem = N ∧ Keeps y z := by
  have hi : Fits (width q) (base q+180*q) := NetMasks.room (lt_of_lt_of_le (Nat.succ_pos _) hv)
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q) y fillArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,fillArgs,Function.update,u.volume,u.base,
      u.size,u.diag,u.endpos]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := MedianFill.entry y.mem q (base q) (count d) (2*q) d
  have reg (i : Fin 9) :
      (Arg.eval y fillArgs).regs ((Layout.low (by decide : 9+2 ≤ 48)).reg i) = x.data.regs i := by
    fin_cases i <;> first | rfl | simp [x,MedianFill.entry,MedianFill.Bank.data,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,fillArgs,Function.update,u.volume,u.diag,u.size,
      u.base,u.endpos,count] <;> omega
  obtain ⟨_,_,le,go,mem,stop⟩ := h.trace
  obtain ⟨z,run,_,eq,fr⟩ := Link.native (limit := 26) (by decide : 9+2 ≤ 48) (by decide)
    (by simp [fillArgs,Arg.dest]) MedianFill.fixed.2.2 ok h.start reg rfl rfl go stop 0
  refine ⟨z,_,run,?_,eq.trans mem,fun i h => fr i h (by omega)⟩
  rw [Link.ticks,show fillArgs.length = 12 from rfl]
  omega

set_option maxHeartbeats 850000 in
theorem scan (u : Loc y d q k j) (hv : d.vol ≤ q)
    (h : MedianScan.Scanned (width q) (base q) (count d) y.mem d a) :
    ∃ z t, scanCall.RunsTo (width q) y z t ∧ t ≤ 13+2*(8*(count d+1)+2) ∧
      z.mem = y.mem ∧ Keeps y z ∧
      z.regs 24 = (MedianScan.cross d (count d) a).getD (count d+1) := by
  have hi : Fits (width q) (base q+180*q) := NetMasks.room (lt_of_lt_of_le (Nat.succ_pos _) hv)
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q) y scanArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,scanArgs,Function.update,u.base,
      u.size,u.diag,u.endpos]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := MedianScan.entry y.mem d (base q) (count d)
  have reg (i : Fin 7) :
      (Arg.eval y scanArgs).regs ((Layout.low (by decide : 7+2 ≤ 48)).reg i) = x.regs i := by
    fin_cases i <;> first | rfl | simp [x,MedianScan.entry,MedianScan.regs,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,scanArgs,Function.update,u.diag,u.size,
      u.base,u.endpos,count] <;> omega
  obtain ⟨_,_,go,mem,stop,et⟩ := h.trace
  obtain ⟨z,run,val,eq,fr⟩ := Link.native (limit := 26) (by decide : 7+2 ≤ 48) (by decide)
    (by simp [scanArgs,Arg.dest]) MedianScan.fixed.2.2 ok h.start reg rfl rfl go stop 24
  refine ⟨z,_,run,?_,eq.trans mem,fun i h => fr i h (by omega),val⟩
  rw [Link.ticks,show scanArgs.length = 11 from rfl,et]
  have := MedianScan.cost_sharp d (count d) a
  omega

set_option maxHeartbeats 850000 in
theorem pair (u : Loc y d q k j) (hv : d.vol ≤ q)
    (ptr : y.regs 24 = (MedianScan.cross d (count d) a).getD (count d+1))
    (h : MedianPair.Written (width q) q (count d) (2*q) y.mem N key d a (MedianScan.cross d (count d) a)) :
    ∃ z, pairCall.RunsTo (width q) y z (14+2*MedianPair.cost d) ∧
      z.mem = N ∧ Keeps y z := by
  have hi : Fits (width q) (base q+180*q) := NetMasks.room (lt_of_lt_of_le (Nat.succ_pos _) hv)
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q) y pairArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,pairArgs,Function.update,u.volume,
      u.diag]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let e := 8*q+2*d.vs.length
  let th := (MedianScan.cross d (count d) a).getD (count d+1)
  let x := MedianPair.entry y.mem q (2*q) th d
  have reg (i : Fin 11) :
      (Arg.eval y pairArgs).regs ((Layout.low (by decide : 11+2 ≤ 48)).reg i) = x.data.regs i := by
    fin_cases i <;> first | rfl | simp [x,MedianPair.entry,MedianPair.regs,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,pairArgs,Function.update,u.volume,u.diag,u.arcpos,
      count,ptr,th]
  obtain ⟨i,m,n,go⟩ := h.trace
  let t := MedianPair.regs N e e (2*q) q th i m n
  have stop : step (width q) MedianPair.program ⟨17,t⟩ = .halt 0 :=
    step_halt (s := ⟨17,t⟩) (i := 0) rfl
  obtain ⟨z,run,_,eq,fr⟩ := Link.native (limit := 26) (by decide : 11+2 ≤ 48) (by decide)
    (by simp [pairArgs,Arg.dest]) MedianPair.fixed.2.2 ok h.initial reg rfl rfl go stop 0
  rw [Link.ticks,show pairArgs.length = 12 from rfl,show 12+2*(13*d.vs.length+1+1)+2 =
    14+2*MedianPair.cost d by unfold MedianPair.cost; omega] at run
  exact ⟨z,run,eq,fun i h => fr i h (by omega)⟩

end DFVS.Flat.LinkEvents
