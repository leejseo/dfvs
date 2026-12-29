import Frontier
import Stack
import Control
import Guarantees
import Ports
import Raw
import Lean

/-! Check the local proofs and the dependency slice used to define the machine. -/
open Lean Elab Command

run_cmd liftCoreM do
  let header := (← getEnv).header
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if [`Cslib, `CslibFrontier].any (·.isPrefixOf mod) ||
        [`Frontier, `Stack, `Control, `Induce, `InitControl, `Keys, `Merge, `Store, `Ports,
           `Search, `Boot, `Trial, `Branch, `DFS, `Solve, `Guarantees,
           `Copy, `Scatter, `SplitStart, `Reinsert, `Isolate, `Slots,
           `Transfer, `Replies, `PackRoot, `GuessInput, `SubsetLoop, `Interleave,
           `GuessGuard, `Guesses,
           `SccBase, `SccStore, `SccUpdate, `SccStep, `SccSim,
           `SccPass, `SccRows, `SccReset, `PivotScan, `Pivot,
           `PivotReply, `SplitPivot, `Publish, `Restoration, `Accumulator,
           `Ascent, `Budgets, `Rounds,
           `Gates, `RegionStage, `RegionBanks, `RegionTest, `Regions, `RegionRounds,
           `MedianClear, `NetMasks, `NetNodes, `NetVertex, `NetArc,
           `NetLayout, `NetBuild, `FlowData, `FlowSetup, `FlowLink,
           `FlowRows, `FlowStep, `FlowLive, `FlowSim, `FlowScan,
           `FlowPath, `FlowRun, `FlowCall, `FlowReverse, `FlowFee,
           `NetFlow, `ResidualEdges, `ResidualRows, `ResidualPass, `Residual,
           `MedianRead, `MedianFill, `MedianScan, `MedianPair, `NetMedian,
           `RootQuery, `QueryRounds,
           `Timeline, `Visit, `Archive,
           `Schedule, `Account, `Joint, `Dedup, `Raw].contains mod then
      modules := modules + 1
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless permitted.contains ax do
            throwError "Unexpected axiom {ax} in {name}"
        checked := checked + 1
  unless modules == 106 do throwError "Unexpected module count {modules}"
  logInfo m!"Checked {checked} declarations in {modules} modules"

#check DFVS.Flat.verify
#check DFVS.Flat.feasible_iff
#check DFVS.Flat.solver
#print axioms DFVS.Flat.bounded
#print axioms DFVS.Flat.run_spec
#print axioms DFVS.Flat.feasible_iff
#print axioms DFVS.Flat.solver
#print axioms DFVS.Flat.Stack.label_trace
#print axioms DFVS.Flat.Stack.instruction_count
#print axioms DFVS.Flat.Stack.arrays
#print axioms DFVS.Flat.Stack.packed
#print axioms DFVS.Flat.capped_solver

#check DFVS.Flat.Control.clipped_spec
#print axioms DFVS.Flat.Control.clipped_spec
#print axioms DFVS.Flat.Control.Journey.boundary
#check DFVS.Flat.Search.solve_spec
#print axioms DFVS.Flat.Search.solve_spec
#print axioms DFVS.Flat.Search.first_halt
#print axioms DFVS.Flat.Search.read_halt
#print axioms DFVS.Flat.Search.halt_table
#print axioms DFVS.Flat.Search.bounded
#print axioms DFVS.Flat.Search.agrees
#print axioms DFVS.Flat.Search.binomial
#print axioms DFVS.Flat.Search.within_deadline
#print axioms DFVS.Flat.Induce.produce
#print axioms DFVS.Flat.Induce.Produces.halt
#print axioms DFVS.Flat.Induce.packed_children
#print axioms DFVS.Flat.Induce.indexed_time
#print axioms DFVS.Flat.Induce.bounded
#print axioms DFVS.Flat.InitControl.run
#print axioms DFVS.Flat.InitControl.spec
#print axioms DFVS.Flat.InitControl.empty_graph
#print axioms DFVS.Flat.Keys.reachable
#print axioms DFVS.Flat.Keys.run_numbered
#print axioms DFVS.Flat.Merge.merge
#print axioms DFVS.Flat.Merge.failure
#print axioms DFVS.Flat.Merge.charge_le
#print axioms DFVS.Flat.Store.realizes
#print axioms DFVS.Flat.Ports.all_entries
#print axioms DFVS.Flat.Ports.clipped

#check DFVS.Flat.Slots.joint
#print axioms DFVS.Flat.Copy.copy
#print axioms DFVS.Flat.Scatter.copy
#print axioms DFVS.Flat.SplitStart.setup_at
#print axioms DFVS.Flat.Reinsert.setup
#print axioms DFVS.Flat.Isolate.execute_restore
#print axioms DFVS.Flat.Slots.Snapshot.transfer
#print axioms DFVS.Flat.PackRoot.build
#print axioms DFVS.Flat.GuessInput.from_diagonal
#print axioms DFVS.Flat.SubsetLoop.enumerate
#print axioms DFVS.Flat.SubsetLoop.accumulate
#print axioms DFVS.Flat.Interleave.execute
#print axioms DFVS.Flat.GuessGuard.prepare
#print axioms DFVS.Flat.Guesses.execute
#print axioms DFVS.Flat.Restoration.execute
#print axioms DFVS.Flat.Restoration.Execution.measured
#print axioms DFVS.Flat.SccRows.execute
#print axioms DFVS.Flat.SccStep.fixed
#print axioms DFVS.Flat.SccStore.simulate
#print axioms DFVS.Flat.SccPass.execute
#print axioms DFVS.Flat.SccReset.execute
#print axioms DFVS.Flat.PivotScan.pivot_eq
#print axioms DFVS.Flat.Pivot.execute
#print axioms DFVS.Flat.Pivot.Computed.measured
#print axioms DFVS.Flat.PivotReply.handoff
#print axioms DFVS.Flat.SplitPivot.execute
#print axioms DFVS.Flat.Publish.execute
#print axioms DFVS.Flat.Accumulator.charge_le
#print axioms DFVS.Flat.Ascent.execute
#print axioms DFVS.Flat.Ascent.port
#print axioms DFVS.Flat.Budgets.Execution.physical
#print axioms DFVS.Flat.Budgets.charge_le
#print axioms DFVS.Flat.Rounds.lift
#print axioms DFVS.Flat.Rounds.charge_le
#print axioms DFVS.Flat.Gates.execute
#print axioms DFVS.Flat.RegionBanks.execute
#print axioms DFVS.Flat.RegionTest.execute
#print axioms DFVS.Flat.Regions.execute
#print axioms DFVS.Flat.RegionRounds.execute
#print axioms DFVS.Flat.RegionRounds.charge_le
#print axioms DFVS.Flat.MedianClear.execute
#print axioms DFVS.Flat.NetMasks.room
#print axioms DFVS.Flat.NetMasks.execute
#print axioms DFVS.Flat.NetNodes.execute
#print axioms DFVS.Flat.NetVertex.execute
#print axioms DFVS.Flat.NetArc.execute
#print axioms DFVS.Flat.NetLayout.value
#print axioms DFVS.Flat.NetBuild.execute
#print axioms DFVS.Flat.FlowSetup.setup
#print axioms DFVS.Flat.FlowRows.execute
#print axioms DFVS.Flat.FlowStep.fixed
#print axioms DFVS.Flat.FlowLive.clearSim
#print axioms DFVS.Flat.FlowLive.scanSim
#print axioms DFVS.Flat.FlowLive.backSim
#print axioms DFVS.Flat.FlowLive.sendSim
#print axioms DFVS.Flat.FlowLive.execute
#print axioms DFVS.Flat.FlowCall.execute
#print axioms DFVS.Flat.FlowReverse.zero
#print axioms DFVS.Flat.FlowReverse.execute
#print axioms DFVS.Flat.FlowFee.charge_le_thirty
#print axioms DFVS.Flat.NetFlow.execute
#print axioms DFVS.Flat.ResidualEdges.execute
#print axioms DFVS.Flat.ResidualRows.execute
#print axioms DFVS.Flat.ResidualPass.execute
#print axioms DFVS.Flat.Residual.execute
#print axioms DFVS.Flat.MedianRead.execute
#print axioms DFVS.Flat.MedianFill.execute
#print axioms DFVS.Flat.MedianScan.execute
#print axioms DFVS.Flat.MedianPair.execute
#print axioms DFVS.Flat.NetMedian.execute
#print axioms DFVS.Flat.RootQuery.charge_le
#print axioms DFVS.Flat.RootQuery.execute
#print axioms DFVS.Flat.RootQuery.Computed.at_root
#print axioms DFVS.Flat.QueryRounds.execute
#print axioms DFVS.Flat.Slots.launch
#print axioms DFVS.Flat.Slots.siblings
#print axioms DFVS.Flat.Slots.finish
#print axioms DFVS.Flat.Slots.schedule
#print axioms DFVS.Flat.Slots.readback
#print axioms DFVS.Flat.Slots.joint
#print axioms DFVS.Flat.GuessGuard.Prepared.tryGuess
#print axioms DFVS.Flat.Guesses.Call.test
#print axioms DFVS.Flat.Dedup.execute
#print axioms DFVS.Flat.Raw.controller
#check DFVS.Flat.Raw.solver
#print axioms DFVS.Flat.Raw.solver
