import LinkNet
import LinkFlow

/-!
# Setting up and running the forward flow query

The number of wires is read by subtracting the start pointer from the
returned end pointer and dividing by three. Clear exactly these flow
words and the adjacent sentinel before entering the search.
-/
namespace DFVS.Flat.LinkForward
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (BankAt Words width GraphAt)
open Indexed (Mask)
open LinkBanks (Loc StateAt)
open LinkFlow (Regs Keeps)
open Pivot (base)
open NetBuild (wireBase)
open Induce (Mem)

variable {V : Type} [Fintype V] {d : Indexed.Data V} {key : V → ℕ} {W S T U I D : Mask V}
  {q k j : ℕ} {x y z : Data 48} {N : Mem}

def startArgs : List (Arg 48) := [
  .copy 36 24,.copy 37 25,.bin .sub 38 37 35,.const 0 3,.bin .div 38 38 0,
  .const 39 16,.bin .mul 39 39 27,.bin .add 39 34 39,
  .const 40 20,.bin .mul 40 40 27,.bin .add 40 34 40,
  .const 41 40,.bin .mul 41 41 27,.bin .add 41 34 41,
  .bin .add 45 27 27,.const 0 1,.bin .add 46 45 0,.bin .add 42 46 0,
  .copy 43 35,.copy 44 26]

def zeroArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 39,.bin .add 3 39 38,.bin .add 3 3 1,.const 4 0]

def wipe := Link.call (Layout.low (by decide : 4+2 ≤ 48)) zeroArgs MedianClear.program 0 0
def forward := ((Segment.assignments startArgs).seq wipe).seq LinkFlow.call

theorem good : forward.Good := by
  have a : wipe.Good := Link.call_good _ _ MedianClear.fixed.2 _ _
  exact ((Segment.assignments_good _).seq a).seq LinkFlow.good

theorem size : forward.size = 339 := rfl

def Positioned (y : Data 48) (d : Indexed.Data V) (q k : ℕ) :=
  Regs y d.nodes.val d.wires.val (2*q+2) (base q) (wireBase q)
    (base q+16*q) (base q+20*q) (base q+40*q) k (2*q) (2*q+1)

omit [Fintype V] in
theorem same (s : Loc y d q k j) (h : Keeps y z) : Loc z d q k j :=
  s.frame (r := 0) (by decide) (fun i hi _ => h i hi)

set_option maxHeartbeats 750000 in
theorem setup (s : LinkWires.Built x y d key q k j W S T U I D) (hv : d.vol ≤ q) :
    (Segment.assignments startArgs).RunsTo (width q) y (Arg.eval y startArgs) 20 ∧
    Loc (Arg.eval y startArgs) d q k j ∧ Positioned (Arg.eval y startArgs) d q k := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := NetMasks.room hq
  have nb : d.wires.val.length ≤ 4*q := by
    rw [Indexed.Data.wires_length]
    unfold Indexed.Data.vol at hv
    omega
  have ok : Arg.Safe (width q) y startArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,startArgs,Function.update,s.out.volume,
      s.out.base,s.out.wire,s.wireEnd]
    unfold base
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  refine ⟨Segment.assign ok,⟨s.out.budget,s.out.volume,s.out.diag,s.out.size,s.out.endpos,
    s.out.arcpos,s.out.exponent,s.out.ctrl,s.out.base,s.out.wire,s.out.rounds⟩,
    ⟨s.out.base,s.nodeEnd,s.wireEnd,?_,?_,?_,?_,?_,s.out.wire,s.out.budget,?_,?_⟩⟩
  all_goals simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,startArgs,Function.update,s.out.volume,
    s.out.base,s.out.wire,s.wireEnd] <;> omega

theorem wipe_run (s : Positioned y d q k) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (h : FlowReverse.Zeroed (width q) (base q+16*q) y.mem N d.wires.val) :
    ∃ z, wipe.RunsTo (width q) y z (8+2*FlowReverse.zeroCost d.wires.val) ∧
      z.mem = N ∧ Keeps y z := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have nb : d.wires.val.length ≤ 4*q := by
    rw [Indexed.Data.wires_length]
    unfold Indexed.Data.vol at hv
    omega
  unfold Positioned at s
  have ok : Arg.Safe (width q) y zeroArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,zeroArgs,Function.update,s.flow,s.count]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let i := base q+16*q
  let e := i+d.wires.val.length+1
  let x := MedianClear.bank y.mem i e
  have hx : x.Bounded (width q) := by
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> apply hi.of_le <;> simp [x,MedianClear.bank,i,e] <;> omega
  have reg (r : Fin 4) :
      (Arg.eval y zeroArgs).regs ((Layout.low (by decide : 4+2 ≤ 48)).reg r) = x.regs r := by
    fin_cases r <;> first | rfl | simp [x,MedianClear.bank,i,e,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,zeroArgs,Function.update,s.flow,s.count]
  have stop : step (width q) MedianClear.program ⟨4,MedianClear.bank N e e⟩ = .halt 0 :=
    step_halt (s := ⟨4,MedianClear.bank N e e⟩) (i := 0) rfl
  obtain ⟨z,run,_,mem,fr⟩ := Link.native (limit := 26) (by decide : 4+2 ≤ 48) (by decide)
    (by simp [zeroArgs,Arg.dest]) MedianClear.fixed.2.2 ok hx reg rfl rfl h.cleared.trace stop 0
  rw [Link.ticks,show zeroArgs.length = 6 from rfl,show 6+2*(4*(d.wires.val.length+1)+1+1)+2 =
    8+2*FlowReverse.zeroCost d.wires.val by rw [FlowReverse.zeroCost_eq]; omega] at run
  exact ⟨z,run,mem,fun i hi => fr i hi (by omega)⟩

def cost (d : Indexed.Data V) (k : ℕ) :=
  77+2*(FlowReverse.zeroCost d.wires.val+FlowCall.cost d.nodes.val d.wires.val k)

variable [DecidableEq V]

theorem simulate (s : LinkWires.Built x y d key q k j W S T U I D) (hv : d.vol ≤ q)
    {a : RamFlow.Banks (Cut.Net.Node V) (Cut.Net.Edge d.rel)} {u : ℕ} {ok : Bool}
    (f : NetFlow.Forward q y.mem N key d (d.net W S T U k I D) k u ok a) :
    ∃ z t, forward.RunsTo (width q) y z t ∧ t ≤ cost d k ∧
      z.mem = N ∧ Loc z d q k j ∧ Positioned z d q k ∧ z.regs 25 = ok.toNat := by
  obtain ⟨A,h,r⟩ := f.calls
  obtain ⟨first,a1,s1⟩ := setup s hv
  obtain ⟨b,second,hb,fr⟩ := wipe_run s1 hv s.out.words h
  subst A
  have s2 : Positioned b d q k := LinkFlow.Regs.frame s1 fr
  obtain ⟨z,t,last,le,mem,g,v⟩ := LinkFlow.simulate (g := d.net W S T U k I D)
    (key := NetNodes.key q key) s2 r
  refine ⟨z,_,(first.seq second).seq last,?_,mem,same a1 (fr.trans g),LinkFlow.Regs.frame s2 g,v⟩
  unfold cost
  omega

end DFVS.Flat.LinkForward
