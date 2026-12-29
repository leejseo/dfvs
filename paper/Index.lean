import DFVS
import Lean
import Frontier
import Stack
import Control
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
import Guarantees

/-! Location data for the manuscript. Use the elaborated environment for the
declaration range and Lean's parser for the signature and proof. A local let
binding in a proposition can itself contain an assignment token. -/
open Lean Elab Command Finset

private def proofRange (env : Environment) (text : String) (start : Nat) : Nat × Nat := Id.run do
  let .ok stx := Parser.runParserCategory env `command text | return (0,0)
  let decl := stx[1]
  unless decl.isOfKind ``Lean.Parser.Command.example || decl.isOfKind ``Lean.Parser.Command.theorem do
    return (0,0)
  let idx : Nat := if decl.isOfKind ``Lean.Parser.Command.example then 1 else 2
  let rhs := decl[idx+1]
  unless rhs.isOfKind ``Lean.Parser.Command.declValSimple do return (0,0)
  let some stop := decl[idx].getTailPos? | return (0,0)
  let body := rhs[1]
  let tm := if body.isOfKind ``Lean.Parser.Term.byTactic then body[1] else body
  let some pos := tm.getPos? | return (0,0)
  let line := fun p => (FileMap.ofString text |>.toPosition p).line + start - 1
  return (line stop, line pos)

run_cmd liftCoreM do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let extra := [`Frontier, `Stack, `Control, `Induce, `InitControl, `Keys, `Merge, `Store, `Ports,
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
           `WalkISANode, `EndPoint, `EndWidth].contains mod
    if (`DFVS).isPrefixOf mod || extra then
      let path := (if extra then "frontier/" else "") ++ mod.toString.replace "." "/" ++ ".lean"
      let lines := ((← IO.FS.readFile path).splitOn "\n").toArray
      for name in data.constNames do
        let user := privateToUserName name
        let loc := (← findDeclarationRanges? name).map (fun r => (r.selectionRange.pos.line, r.range.endPos.line))
        let (line, last) := loc.getD (0,0)
        let (sigEnd, body) := if line > 0 && (lines[line-1]!).contains "theorem " then
          proofRange env (String.intercalate "\n" (lines.extract (line-1) last).toList) line
          else (0,0)
        IO.println s!"{mod}\t{user}\t{line}\t{last}\t{name}\t{sigEnd}\t{body}"

  -- Anonymous examples have no persistent declaration ranges. Parse the
  -- separate command blocks of Tests.lean with the same parser as above.
  let tests := ((← IO.FS.readFile "Tests.lean").splitOn "\n").toArray
  let mut number := 0
  for i in [:tests.size] do
    if tests[i]!.startsWith "example " then
      number := number + 1
      let mut last := i+1
      while last < tests.size && !tests[last]!.trimAscii.isEmpty do
        last := last + 1
      let text := String.intercalate "\n" (tests.extract i last).toList
      let (sigEnd, body) := proofRange env text (i+1)
      if body == 0 then throwError "Unable to parse example at Tests.lean:{i+1}"
      IO.println s!"Tests\ttest{number}\t{i+1}\t{last}\t_\t{sigEnd}\t{body}"
