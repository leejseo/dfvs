import LinkRanks
import LinkBack
import NetMedian

/-! # Residual SCC ranks from the original wires and final flow

The node array is copied above the two live parent arrays. Two
returned cursors supply the actual ends of the diagonal and the
residual edge array. Only after reading the rows do we replace the
second cursor by a conservative bound for the DFS clock.
-/
namespace DFVS.Flat.LinkResidual
open Cslib.WordRAM Cut.Net
open Link (Arg Layout Segment)
open Induce (Mem)
open Slots (Words width)
open LinkFlow (Keeps Regs)
open LinkBanks (Loc)
open LinkBack (Reversed)
open Pivot (base)
open NetBuild (wireBase)

variable {V : Type} [Fintype V] {d : Indexed.Data V} {q k j : ℕ}
  {y z : Data 48} {N : Mem} {a : Node V → ℕ}
  {g : Flow.Network (Node V) (Edge d.rel)} {f : Edge d.rel → ℕ}

def copyArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 34,.copy 3 36,.const 4 28,
  .bin .mul 4 4 27,.bin .add 4 34 4,.const 5 0,.const 6 0]

def edgeArgs : List (Arg 48) := [
  .const 0 0,.const 1 0,.copy 2 35,.const 3 3,.bin .mul 3 3 38,.bin .add 3 2 3,
  .copy 4 39,.copy 5 23,.const 6 0,.const 7 0,.const 8 0,.const 9 0,.const 10 0]

def rowArgs : List (Arg 48) := [
  .const 17 48,.bin .mul 17 17 27,.bin .add 17 34 17,
  .const 19 10,.bin .mul 19 19 27,.const 20 28,.bin .mul 20 20 27,
  .bin .add 20 34 20,.bin .sub 21 36 34]

def dfsArgs : List (Arg 48) := [.const 22 4,.bin .mul 22 22 38,.bin .add 22 23 22]

def copyCall := Link.call (Layout.low (by decide : 6+2 ≤ 48)) copyArgs Copy.program 0 23
def edgeCall := Link.call (Layout.low (by decide : 10+2 ≤ 48)) edgeArgs ResidualEdges.program 0 22

def ranks :=
  let emit := (copyCall.seq edgeCall).seq (Segment.assignments rowArgs)
  ((emit.seq LinkPivot.rowCall).seq (Segment.assignments dfsArgs)).seq LinkRanks.searches

theorem good : ranks.Good := by
  have a : copyCall.Good := Link.call_good _ _ Copy.fixed.2 _ _
  have b : edgeCall.Good := Link.call_good _ _ ResidualEdges.fixed.2 _ _
  have c := ((a.seq b).seq (Segment.assignments_good rowArgs)).seq LinkPivot.row_good
  exact (c.seq (Segment.assignments_good _)).seq LinkRanks.good

theorem copy (s : Loc y d q k j) (p : Reversed y d q) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (h : Copy.Copied (width q) y.mem N (base q) (base q+28*q) (SccStore.vector a d.nodes.val)) :
    ∃ z, copyCall.RunsTo (width q) y z (11+2*(12*d.nodes.val.length+2)) ∧ z.mem = N ∧
      Keeps y z ∧ z.regs 23 = base q+28*q+2*d.nodes.val.length := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have len := d.nodes_length
  unfold Indexed.Data.vol at hv
  unfold Reversed at p
  have ok : Arg.Safe (width q) y copyArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,copyArgs,Function.update,s.volume,s.base]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := (Copy.entry y.mem (base q) (base q+28*q) (2*d.nodes.val.length)).data
  have hx : x.Bounded (width q) := by
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> apply hi.of_le <;> simp [x,Copy.entry,Copy.Bank.data] <;> omega
  have reg (r : Fin 6) :
      (Arg.eval y copyArgs).regs ((Layout.low (by decide : 6+2 ≤ 48)).reg r) = x.regs r := by
    fin_cases r <;> first | rfl | simp [x,Copy.entry,Copy.Bank.data,Layout.low,Arg.eval,Arg.assign,
      Arg.value,Arg.dest,copyArgs,Function.update,s.volume,s.base,p.limit]
  obtain ⟨last,run⟩ := h.trace
  rw [SccStore.length_vector] at run
  let t := (⟨N,base q+2*d.nodes.val.length,base q+2*d.nodes.val.length,
    base q+28*q+2*d.nodes.val.length,last⟩ : Copy.Bank).data
  have stop : step (width q) Copy.program ⟨6,t⟩ = .halt (base q+28*q+2*d.nodes.val.length) :=
    step_halt (s := ⟨6,t⟩) (i := 4) rfl
  obtain ⟨z,go,val,mem,fr⟩ := Link.native (limit := 26) (by decide : 6+2 ≤ 48) (by decide)
    (by simp [copyArgs,Arg.dest]) Copy.fixed.2.2 ok hx reg rfl rfl run stop 23
  rw [Link.ticks,show copyArgs.length = 9 from rfl,show 9+2*(6*(2*d.nodes.val.length)+1+1)+2 =
    11+2*(12*d.nodes.val.length+2) by omega] at go
  exact ⟨z,go,mem,fun i h => fr i h (by omega),val⟩

theorem emit (s : Loc y d q k j) (p : Reversed y d q) (hv : d.vol ≤ q)
    (ptr : y.regs 23 = base q+28*q+2*d.nodes.val.length)
    (h : ResidualEdges.Built (width q) (wireBase q) (base q+16*q)
      (base q+28*q+2*d.nodes.val.length) y.mem N a g f d.wires.val) :
    ∃ z t, edgeCall.RunsTo (width q) y z t ∧ t ≤ 15+2*ResidualEdges.cost d.wires.val ∧
      z.mem = N ∧ Keeps y z ∧ z.regs 23 = base q+28*q+2*d.nodes.val.length ∧
      z.regs 22 = base q+28*q+2*d.nodes.val.length+2*(ResidualEdges.edges g f d.wires.val).length := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have len := d.wires_length
  unfold Indexed.Data.vol at hv
  unfold Reversed at p
  have ok : Arg.Safe (width q) y edgeArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,edgeArgs,Function.update,s.wire,p.count,
      wireBase]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := ResidualEdges.entry y.mem (wireBase q) (base q+16*q)
      (base q+28*q+2*d.nodes.val.length) d.wires.val.length
  have reg (r : Fin 10) :
      (Arg.eval y edgeArgs).regs ((Layout.low (by decide : 10+2 ≤ 48)).reg r) = x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,ResidualEdges.entry,ResidualEdges.Bank.data,Layout.low,
      Arg.eval,Arg.assign,Arg.value,Arg.dest,edgeArgs,Function.update,s.wire,p.count,p.flow,ptr]
  obtain ⟨_,_,le,run,mem,stop⟩ := h.trace
  obtain ⟨z,go,val,eq,fr⟩ := Link.native (limit := 23) (by decide : 10+2 ≤ 48) (by decide)
    (by simp [edgeArgs,Arg.dest]) ResidualEdges.fixed.2.2 ok h.start reg rfl rfl run stop 22
  refine ⟨z,_,go,?_,eq.trans mem,fun i h => fr i (by omega) (by omega),
    (fr 23 (by decide) (by decide)).trans ptr,val⟩
  rw [Link.ticks,show edgeArgs.length = 13 from rfl]
  omega

theorem prepare {m : ℕ} (s : Loc y d q k j) (p : Reversed y d q) (hv : d.vol ≤ q)
    (ptr : y.regs 23 = base q+28*q+2*d.nodes.val.length)
    (last : y.regs 22 = base q+28*q+2*d.nodes.val.length+2*m) :
    (Segment.assignments rowArgs).RunsTo (width q) y (Arg.eval y rowArgs) 9 ∧
    LinkRanks.AtRows (Arg.eval y rowArgs) (10*q) (base q+48*q) (base q+28*q)
      d.nodes.val.length m ∧ Keeps y (Arg.eval y rowArgs) := by
  have hi : Fits (width q) (base q+180*q) := NetMasks.room (lt_of_lt_of_le (Nat.succ_pos _) hv)
  have nl := d.nodes_length
  unfold Indexed.Data.vol at hv
  unfold Reversed at p
  have ok : Arg.Safe (width q) y rowArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,rowArgs,Function.update,s.volume,s.base,
      p.limit]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  refine ⟨Segment.assign ok,⟨?_,?_,?_,?_,last,ptr⟩,
    fun i h => Arg.away _ _ _ (by simp [rowArgs,Arg.dest]; omega)⟩
  all_goals simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,rowArgs,Function.update,s.volume,s.base,p.limit]

theorem clock {m : ℕ} (p : Reversed y d q) (hv : d.vol ≤ q)
    (r : LinkRanks.AtRows y (10*q) (base q+48*q) (base q+28*q) d.nodes.val.length m) :
    (Segment.assignments dfsArgs).RunsTo (width q) y (Arg.eval y dfsArgs) 3 ∧
    LinkRanks.AtRows (Arg.eval y dfsArgs) (10*q) (base q+48*q) (base q+28*q)
      d.nodes.val.length (2*d.wires.val.length) ∧ Keeps y (Arg.eval y dfsArgs) := by
  have hi : Fits (width q) (base q+180*q) := NetMasks.room (lt_of_lt_of_le (Nat.succ_pos _) hv)
  have nl := d.nodes_length
  have wl := d.wires_length
  unfold Indexed.Data.vol at hv
  unfold Reversed at p
  have ok : Arg.Safe (width q) y dfsArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,dfsArgs,Function.update,p.count,r.arcpos]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  refine ⟨Segment.assign ok,⟨r.rows,r.volume,r.diag,r.size,?_,r.arcpos⟩,
    fun i h => Arg.away _ _ _ (by simp [dfsArgs,Arg.dest]; omega)⟩
  simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,dfsArgs,Function.update,p.count,r.arcpos]
  omega

theorem execute [DecidableEq V] (s : Loc y d q k j) (p : Reversed y d q) (hd : d.Valid)
    (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (h : Residual.Computed (width q) (10*q) (base q) (wireBase q) (base q+16*q)
      (base q+28*q) (base q+48*q) y.mem N a g f d.nodes.val d.wires.val) :
    ∃ z t, ranks.RunsTo (width q) y z t ∧ t ≤ 127+2*Residual.cost d.nodes.val d.wires.val ∧
      z.mem = N ∧ Keeps y z := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have size := h.size
  have nl := d.nodes_length
  have wl := d.wires_length
  have le := ResidualEdges.length_le g f d.wires.val
  have vol := hv
  unfold Indexed.Data.vol at vol
  obtain ⟨A,B,C,c,e,r,u⟩ := h.trace
  obtain ⟨z,goC,eqC,frC,ptr⟩ := copy s p hv hm c
  subst A
  obtain ⟨z',_,goE,leE,eqE,frE,ptr',last⟩ := emit (LinkForward.same s frC)
    (Regs.frame p frC) hv ptr e
  subst B
  have keep := frC.trans frE
  obtain ⟨goP,rs,frP⟩ := prepare (LinkForward.same s keep) (Regs.frame p keep) hv ptr' last
  obtain ⟨z'',goR,frR,eqR⟩ := LinkRanks.rows rs (by omega) e.words (hi.of_le (by omega))
    (by omega) r
  subst C
  have upto := (keep.trans frP).trans frR.high
  obtain ⟨goK,ds,frK⟩ := clock (Regs.frame p upto) hv (rs.frame frR)
  obtain ⟨v,_,goD,leD,frD,eqD⟩ := LinkRanks.measured ds hd.nodes_enum hd.wires_enum
    (by omega) (by omega) (by omega) (hi.of_le (by omega)) u
  have run := ((((goC.seq goE).seq goP).seq goR).seq goK).seq goD
  refine ⟨v,_,run,?_,eqD,(upto.trans frK).trans frD.high⟩
  unfold Residual.cost
  omega

end DFVS.Flat.LinkResidual
