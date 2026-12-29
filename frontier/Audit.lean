import Frontier
import Stack
import Control
import Guarantees
import Ports
import Raw
import LinkWork
import LinkRound
import CutBridge
import GateGuard
import TicketStatic
import RowTotal
import LinkRawSplit
import LinkAnswer
import LinkEnumeration
import EndWidth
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
           `Schedule, `Account, `Joint, `Dedup, `Raw,
           `CheckCycle, `CheckMask, `CheckSet, `CutPath, `CutPick,
           `CutStage, `FarSide, `GateFilter, `GatePool, `GateWitness,
           `GuessIsolate, `GuessUnion, `GuessWork, `LinkArgs, `LinkCall,
           `LinkData, `LinkRun, `LinkStep, `LinkTransfer, `LinkWork,
           `Mixed, `MixedCall, `MixedFeed, `Pool, `TicketCost,
           `TicketCredit, `TicketDigits, `TicketLink, `TicketSupply, `TicketLoop, `TicketPort,
           `TicketSearch, `WalkBuild, `WalkCalls, `WalkReach, `WalkRun,
           `WorkMemory, `WorkTransfer,
           `GateLive, `MaskLoad, `GateMachine, `GateMove, `GateVisit,
           `GateLoop, `GateStart, `GateSelect, `WalkState, `WalkUpdate,
           `MaskDiff, `CutLoad, `CutFeed, `PoolResident, `GateResident,
           `GateResult, `Shade, `ShadeMark, `ShadeWrite, `ShadeRead,
           `ShadeFeed, `ShadeColor, `WalkBlock, `ThinCounter, `ThinStep,
           `ThinRun, `ThinNest, `WalkBranch, `WalkSelect, `FieldScan,
           `ProfileParse, `ParsedLoop, `RadixStep, `RadixRun, `RadixList,
           `ProfileScore, `ProfileAnchor, `ProfileLayout, `OuterInit, `RadixBatch,
           `RadixCharge, `CutControl, `CutDrive, `CutSide, `CutBridge,
           `LinkInput, `LinkScale, `LinkLaunch, `LinkDispatch, `LinkRows,
           `LinkPass, `LinkPivot, `LinkZero, `LinkReply, `LinkSplit,
           `LinkFront, `LinkBanks, `LinkMasks, `LinkWires, `LinkNet,
           `LinkFlow, `LinkForward, `LinkOut, `LinkBack, `LinkGuard,
           `LinkTables, `LinkQuery, `LinkRound,
           `ExactBoundary, `RowControl, `RowInstr, `RowPath, `RowMask,
           `RowInterval, `RowPlan, `RowOrder, `RowLive, `RowCharge,
           `RowBatch, `RowTotal, `Relocate, `LoadRegs, `ComposeRAM,
           `FuseStep, `FuseRows, `FuseCharge, `ProfileStart, `ProfileMachine,
           `ProfileCopy, `TicketCore, `TicketLift, `TicketEnter, `TicketWorker,
           `TicketWalk, `TicketController, `TicketBoot, `TicketMachine, `TicketTotal,
           `LinkChoice, `LinkTrial, `LinkCheck, `LinkSend, `LinkMerge,
           `LinkFinish, `LinkDoor, `LinkRoute, `LinkPause, `LinkService,
           `LinkExecute, `GateGuard, `TicketStatic, `LinkRanks, `LinkSubgraph,
           `LinkResidual, `LinkEvents, `LinkMedian, `LinkGate, `LinkRegions,
           `LinkFilter, `LinkAcyclic, `LinkDivision, `LinkIf, `LinkPlace,
           `LinkExit, `LinkSideExit, `LinkRoundMedian, `LinkAdvance, `LinkRounds,
           `LinkSeparator, `LinkRawSplit, `LinkPorts, `LinkDriver, `LinkPathNet,
           `LinkPathSweep, `LinkPathMasks, `LinkPathQuery, `LinkPathInspect, `LinkPathEntry,
           `LinkPathFee, `LinkPathDrive, `LinkPathRun, `LinkProjectCopy, `LinkProjectFlow,
           `LinkProjectBuild, `LinkProjectReach, `LinkProject, `LinkWitness, `LinkSelectCall,
           `LinkSelect, `LinkExtract, `LinkTerminals, `LinkReserve, `LinkSelector,
           `LinkAnswer, `LinkCarry, `LinkVisits, `LinkCycle, `LinkRaise,
           `LinkReset, `LinkVisit, `LinkIterate, `LinkKeys, `LinkInitial,
           `LinkEnumeration,
           `LinkStage, `LinkArchive, `LinkPoolEnd, `ResidentISA, `ResidentISAFrame,
           `ResidentISAGuard, `ResidentISATrial, `ResidentISAGate, `ResidentISACut, `ResidentISAPool,
           `ResidentISARun, `ResidentISASolve, `WalkISAGate, `WalkISAFrame, `WalkISAState,
           `WalkISAThin, `WalkISAShade, `WalkISAJobs, `WalkISARead, `WalkISABatch,
           `WalkISACut, `WalkISANest, `WalkISAExpand, `WalkISAChoose, `WalkISAColor,
           `WalkISARoute, `WalkISAPlan, `WalkISAMotion, `WalkISAChildren, `WalkISAArchive,
           `WalkISAPivot, `WalkISACheck, `TicketFee, `WalkISACert, `WalkISATraversal,
           `RecMove, `RecData, `RecArchive, `RecChild, `RecHeader,
           `RecSpawn, `RecNext, `RecJoin, `RecPlan, `RecProgram,
           `RecDispatch, `RecContinue, `RecVisits, `RecRun, `RecRoot,
           `TicketPatch, `TicketWindow, `RecCallback, `RecLocal, `RecClean,
           `RecWide, `RecLift, `RecInit, `RecStart, `RecSolve,
           `TicketAccess, `TicketBridge, `TicketInit, `TicketService, `BackRegisters,
           `BackTrace, `TicketBackCode, `TicketWitness, `TicketClean, `TicketBack,
           `BackCompression, `BackCursor, `BackBank, `BackInsert, `BackScatter,
           `BackDelivery, `BackApply, `BackFrame, `BackLimit, `BackLoop,
           `BackMove, `BackWalk, `BackUnwind, `BackRewind, `BackBudget,
           `BackTries, `BackReturn, `BackSetup, `BackAPI, `RecAttachSetup,
           `TicketFinish, `RecAttachTrace, `RecAttach, `BackClear, `BackList,
           `BackSeed, `BackHeader, `BackDescent, `BackArchive, `BackSolve,
           `WalkISATicket, `WalkISAPlacement, `WalkISAScrub, `WalkISAPort, `WalkISACall,
           `WalkWork, `WalkVote, `WalkWorker, `TicketQueryCore, `TicketQueryRun,
           `TicketQueryArgs, `TicketQuery, `TicketLocate, `TicketStored, `WalkRepeat,
           `WalkParts, `WalkLive, `WalkRounds, `TicketFields, `WalkPaintRead,
           `WalkPaintLoop, `WalkPaintData, `WalkPaintCall, `WalkAscendScan, `WalkAscend,
           `WalkPaint, `WalkISAReadLoop, `TicketAddress, `WalkISALeaf, `TicketTally,
           `TicketSeekCode, `TicketSeekRow, `TicketSeekRun, `TicketOffset, `WalkOuter,
           `WalkOpen, `WalkSweep, `EndAssembly, `EndSpec, `WalkISANodeBase,
           `WalkISANodeThin, `WalkISANodeNest, `WalkISANodeRead, `WalkISANodeArgs, `WalkISANodePick,
           `WalkISANode, `EndPoint, `EndWidth].contains mod then
      modules := modules + 1
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless permitted.contains ax do
            throwError "Unexpected axiom {ax} in {name}"
        checked := checked + 1
  unless modules == 456 do throwError "Unexpected module count {modules}"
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
#print axioms DFVS.Flat.CheckCycle.execute
#print axioms DFVS.Flat.CheckMask.execute
#print axioms DFVS.Flat.CheckSet.execute
#print axioms DFVS.Flat.CutStage.install
#print axioms DFVS.Flat.CutPath.execute
#print axioms DFVS.Flat.FarSide.execute
#print axioms DFVS.Flat.GatePool.execute
#print axioms DFVS.Flat.GatePool.charge_le
#print axioms DFVS.Flat.GuessIsolate.execute
#print axioms DFVS.Flat.GuessUnion.execute_of_fits
#print axioms DFVS.Flat.GuessWork.execute
#print axioms DFVS.Flat.GuessWork.charge_le
#print axioms DFVS.Flat.Guesses.Resume.output
#print axioms DFVS.Flat.Link.Linked.runs
#print axioms DFVS.Flat.Link.Linked.safe
#print axioms DFVS.Flat.Link.Arg.run
#print axioms DFVS.Flat.Link.invoke
#print axioms DFVS.Flat.LinkTransfer.execute
#print axioms DFVS.Flat.LinkTransfer.fixed
#print axioms DFVS.Flat.Mixed.execute
#print axioms DFVS.Flat.MixedFeed.execute
#print axioms DFVS.Flat.Pool.execute
#print axioms DFVS.Flat.Pool.charge_le
#print axioms DFVS.Flat.TicketCost.paid
#print axioms DFVS.Flat.TicketCredit.paid
#print axioms DFVS.Flat.TicketLoop.execute
#print axioms DFVS.Flat.TicketLink.measured
#print axioms DFVS.Flat.TicketLink.total
#print axioms DFVS.Flat.TicketSearch.execute
#print axioms DFVS.Flat.TicketSearch.charge_le
#print axioms DFVS.Flat.WalkBuild.execute
#print axioms DFVS.Flat.WalkReach.execute
#print axioms DFVS.Flat.WalkRun.execute
#print axioms DFVS.Flat.WalkRun.charge_le
#print axioms DFVS.Flat.WorkTransfer.execute
#print axioms DFVS.Flat.CutControl.cut
#print axioms DFVS.Flat.CutControl.gate
#print axioms DFVS.Flat.CutLoad.choose
#print axioms DFVS.Flat.CutLoad.charge_le
#print axioms DFVS.Flat.GateResident.execute
#print axioms DFVS.Flat.LinkFront.zero_budget
#print axioms DFVS.Flat.LinkRound.execute
#print axioms DFVS.Flat.ProfileScore.execute
#print axioms DFVS.Flat.RadixBatch.search
#print axioms DFVS.Flat.RadixBatch.charge_le
#print axioms DFVS.Flat.Shade.color
#print axioms DFVS.Flat.ThinCounter.counted
#print axioms DFVS.Flat.ThinNest.execute
#print axioms DFVS.Flat.ThinNest.cost_le
#print axioms DFVS.Flat.WalkBlock.get
#print axioms DFVS.Flat.WalkSelect.choose
#print axioms DFVS.Flat.WalkState.start
#print axioms DFVS.Flat.WalkState.update
#print axioms DFVS.Flat.WalkState.finish
#print axioms DFVS.Flat.LinkSelect.solve
#print axioms DFVS.Flat.LinkSelect.linked
#print axioms DFVS.Flat.LinkRawSplit.execute
#print axioms DFVS.Flat.LinkSeparator.execute
#print axioms DFVS.Flat.LinkTrial.stage
#print axioms DFVS.Flat.LinkTrial.Stage.run
#print axioms DFVS.Flat.LinkCarry.execute
#print axioms DFVS.Flat.LinkCarry.iterate
#print axioms DFVS.Flat.TicketMachine.search
#print axioms DFVS.Flat.TicketMachine.execute
#print axioms DFVS.Flat.TicketMachine.charge_le
#print axioms DFVS.Flat.RowBatch.charge_le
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
#check DFVS.Flat.EndPoint.dfvs
#print DFVS.Flat.EndSpec.Exact
#print axioms DFVS.Flat.EndPoint.program
#print axioms DFVS.Flat.Back.restore
#print axioms DFVS.Flat.TicketBack.Journey.runs
#print axioms DFVS.Flat.WalkISA.OuterLoop.sweep
#print axioms DFVS.Flat.RecAttach.solver
#print axioms DFVS.Flat.EndSpec.exact_bits
#print axioms DFVS.Flat.EndPoint.fixed
#print axioms DFVS.Flat.EndPoint.size
#print axioms DFVS.Flat.EndPoint.widen
#print axioms DFVS.Flat.EndPoint.nonempty
#print axioms DFVS.Flat.EndPoint.dfvs
