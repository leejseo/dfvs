import NetBuild
import FlowReverse
import FlowRows
import FlowRun

/-!
# The two branch costs of the split-network query

Only the successful branch pays to reverse the wires, link their new
rows, and perform the second search. The common cost includes the six
input masks and the initialization of the flow array.
-/
namespace DFVS.Flat.FlowFee
open Indexed (Mask Code)
open private arcs_time from DFVS.RamNetBase
open private tablesFrom loops loops_time from DFVS.RamNet

variable {V E : Type}

def one (vs : List V) (L : List E) (p : ℕ) :=
  FlowRows.cost vs L + FlowLive.cost vs L p

theorem one_eq (vs : List V) (L : List E) (p : ℕ) :
    one vs L p = 6*vs.length+39*L.length+30*FlowSetup.ticks vs L p+5 := by
  unfold one FlowRows.cost FlowRows.clearCost FlowRows.linkCost FlowLive.cost
  omega

theorem build_eq (d : Indexed.Data V) :
    NetBuild.cost d = 100*d.vs.length+13*d.es.length+29 := by
  unfold NetBuild.cost NetMasks.cost Publish.cost NetNodes.cost NetVertex.cost NetArc.cost
  omega

variable [Fintype V] [DecidableEq V] (d : Indexed.Data V) (W S T U : Mask V)
  (p : ℕ) (I D : Mask V)

def charge :=
  NetBuild.cost d + FlowReverse.zeroCost d.wires.val + one d.nodes.val d.wires.val p +
    if (d.flowTables W S T U p I D).val.isSome then
      FlowReverse.cost d.wires.val + one d.nodes.val d.wires.val 0
    else 0

/-- Exact indexed cost. Each pass counts both lists, runs its clock,
and pays for its sequencing and return. -/
theorem time_eq :
    (d.flowTables W S T U p I D).time =
      4*d.vs.length+2*d.es.length+3*(d.nodes.val.length+d.wires.val.length)+
      FlowSetup.ticks d.nodes.val d.wires.val p+15+
      if (d.flowTables W S T U p I D).val.isSome then
        3*(d.nodes.val.length+d.wires.val.length)+FlowSetup.ticks d.nodes.val d.wires.val 0+8
      else 0 := by
  have n : d.nodes.time = 2*d.vs.length+1 := by
    rw [Indexed.Data.nodes,Code.time_back]
  have m : d.wires.time = 2*d.es.length+1+(2*d.vs.length+1)+1 := by
    simp only [Indexed.Data.wires,Code.time_bind,Code.time_back,arcs_time]
  simp only [Indexed.Data.flowTables,Code.time_bind,Code.val_bind,n,m,tablesFrom,loops_time,
    RamFlow.deadline,FlowSetup.ticks]
  rcases Option.eq_none_or_eq_some (RamFlow.output
      (loops (d.net W S T U p I D) d.nodes.val d.wires.val (fun _ => 0) p).val)
      with h|⟨t,h⟩ <;>
    simp only [h,Code.time_bind,Code.val_bind,Code.val_pure,Code.time_pure,loops_time,
      RamFlow.deadline,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
      if_false,if_true] <;> omega

/-- Exact formula for the instruction allowance. Individual searches
can halt earlier than the amount reserved by the clock. -/
theorem charge_eq :
    charge d W S T U p I D =
      100*d.vs.length+13*d.es.length+6*d.nodes.val.length+43*d.wires.val.length+
      30*FlowSetup.ticks d.nodes.val d.wires.val p+40+
      if (d.flowTables W S T U p I D).val.isSome then
        6*d.nodes.val.length+54*d.wires.val.length+30*FlowSetup.ticks d.nodes.val d.wires.val 0+7
      else 0 := by
  rw [charge,build_eq,FlowReverse.zeroCost_eq,one_eq,one_eq,FlowReverse.cost]
  split <;> omega

theorem charge_le_thirty :
    charge d W S T U p I D ≤ 30*(d.flowTables W S T U p I D).time := by
  rw [time_eq,charge_eq]
  split <;> omega

theorem charge_le :
    charge d W S T U p I D ≤ 32*(d.flowTables W S T U p I D).time :=
  (charge_le_thirty d W S T U p I D).trans (Nat.mul_le_mul_right _ (by decide))

end DFVS.Flat.FlowFee
