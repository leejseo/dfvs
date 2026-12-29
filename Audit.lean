import DFVS
import Lean

/-! Check the axiom dependencies of project declarations, including
private declarations. Print the public interface of the main results. -/
open Lean Elab Command
#check DFVS.theorem1
#check DFVS.theorem2
#check DFVS.multigraph_scan
#check DFVS.totalVisits_bound
#check DFVS.corollary10
#check DFVS.proposition9
#check DFVS.card_candidate_sharp
#check DFVS.candidate_singleton_max
#print axioms DFVS.theorem1
#print axioms DFVS.theorem2
#print axioms DFVS.multigraph_scan
#print axioms DFVS.totalVisits_bound
#print axioms DFVS.corollary10
#print axioms DFVS.proposition9
#print axioms DFVS.card_candidate_sharp
#print axioms DFVS.candidate_singleton_max

run_cmd liftCoreM do
  let header := (← getEnv).header
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if (`DFVS).isPrefixOf mod then
      modules := modules + 1
      for name in data.constNames do
        let deps ← collectAxioms name
        for ax in deps do
          unless permitted.contains ax do
            throwError "Unexpected axiom {ax} in {name}"
        checked := checked + 1
  logInfo m!"Checked {checked} declarations in {modules} DFVS modules"

/- Inspect the definition bodies reachable from the public algorithms, without
following the bodies of their correctness theorems. An accidental substitution
of a specification by exhaustive search is a regression even when the answers
are extensionally identical. -/
private def checkAlgorithm (root : Name) : CoreM Unit := do
  let env ← getEnv
  let mut todo := [root]
  let mut checked : NameSet := {}
  while !todo.isEmpty do
    let head :: rest := todo | break
    todo := rest
    if checked.contains head then continue
    checked := checked.insert head
    let some (.defnInfo info) := env.find? head | continue
    for ref in info.value.getUsedConstants do
      if (`DFVS).isPrefixOf (privateToUserName ref) then todo := ref :: todo

  let input := if root == `DFVS.dfvsMulti then [`DFVS.Arcs.collapse] else []
  let required := input ++ [`DFVS.dfvs, `DFVS.Recursive.measuredSearch, `DFVS.Recursive.meteredSplit,
    `DFVS.Compression.measuredOracle, `DFVS.Compression.measuredCall, `DFVS.Profile.executeVisits,
    `DFVS.Profile.runVisitsWith, `DFVS.Profile.prepareVisits, `DFVS.Profile.maskTable,
    `DFVS.Profile.maskPrefix, `DFVS.Cycle.visits, `DFVS.locate, `DFVS.Cut.aheadRun,
    `DFVS.measuredFilter, `DFVS.measuredCandidate, `DFVS.Cut.Net.countedSearch, `DFVS.treeCharge,
    `DFVS.Cut.filterBoundaries, `DFVS.Cut.filterGates, `DFVS.Scan.positive, `DFVS.Scan.run,
    `DFVS.Flow.Network.cappedWith, `DFVS.Flow.Network.augmentWith, `DFVS.Flow.Network.numbering,
    `DFVS.Flow.Network.Explore.rows, `DFVS.Flow.Network.Explore.traverseWith,
    `DFVS.SCC.rank, `DFVS.Cycle.pivot, `DFVS.Cycle.decideFVS, `DFVS.decideAccept,
    `DFVS.Recursive.rootStage, `DFVS.Recursive.measuredRegions, `DFVS.Recursive.pickTables]
  for name in required do
    unless checked.contains name do
      throwError "Missing implementation {name} in {root}"
  let forbidden := [`DFVS.Cut.farQuery, `DFVS.Cut.smallSides, `DFVS.Cut.gateSides,
    `DFVS.Cut.smallFilter, `DFVS.Recursive.finiteSelector, `DFVS.candidate,
    `DFVS.Flow.Network.execute, `DFVS.Flow.Network.lastFlow, `DFVS.Flow.Network.Explore.outgoing,
    `DFVS.Profile.allowance, `DFVS.Profile.masks, `DFVS.Cut.Net.pathSearches, `DFVS.Recursive.Order.entry,
    `DFVS.results, `DFVS.Reach, `DFVS.front, `DFVS.Flow.Network.Numbering.side]
  for name in forbidden do
    if checked.contains name then
      throwError "Unexpected reference to {name} in {root}"
  logInfo m!"{root} implementation checks passed ({required.length} required, {forbidden.length} excluded)"

run_cmd liftCoreM do
  checkAlgorithm `DFVS.dfvs
  checkAlgorithm `DFVS.dfvsMulti
  checkAlgorithm `DFVS.dfas

#check DFVS.Ram.hybrid_eq
#check DFVS.Ram.base
#print axioms DFVS.Ram.hybrid_spec
#print axioms DFVS.RamStream.machine
#print axioms DFVS.RamStream.machine_eq
#print axioms DFVS.RamStream.halted_iff
#print axioms DFVS.RamFilter.Rows.measured
#print axioms DFVS.RamInput.halted_iff

/- The transition functions must not call the classical encodings used
to relate the abstract graphs and the machine inputs in their proofs. -/
run_cmd liftCoreM do
  let kernels := [`DFVS.RamInput.step, `DFVS.RamReach.step, `DFVS.RamCycle.step,
    `DFVS.RamCycle.clearTick, `DFVS.RamCheck.tick, `DFVS.RamStream.next,
    `DFVS.RamStream.output, `DFVS.RamStream.consume, `DFVS.Ram.entry, `DFVS.Ram.entryStep]
  for name in kernels do
    let deps ← collectAxioms name
    if deps.contains `Classical.choice then
      throwError "Classical choice in machine routine {name}"
  logInfo m!"Checked {kernels.length} machine routines for independence from Classical.choice"

#check DFVS.Indexed.WordRAM.physical
#print axioms DFVS.Indexed.WordRAM.physical
#print axioms DFVS.Indexed.WordRAM.solver
#print axioms DFVS.Indexed.Data.disjoint_spec
#print axioms DFVS.Indexed.Data.Valid.solveValid_spec
#print axioms DFVS.Indexed.Size.Scope.flow
#print axioms DFVS.Indexed.Size.Parameters.fields
#print axioms DFVS.Indexed.Control.first
#print axioms DFVS.RamAddress.scan_refines
#print axioms DFVS.RamTicket.program_time
#print axioms DFVS.RamScc.safe_passes
#print axioms DFVS.RamFlow.safe_iterate
#check DFVS.Indexed.WordRAM.solve_spec
#print axioms DFVS.Indexed.WordRAM.solve_spec
#print axioms DFVS.Indexed.WordRAM.dispatch_exact
#print axioms DFVS.Indexed.WordRAM.execute_eq

#check DFVS.Indexed.Packed.first_halt
#print axioms DFVS.Indexed.Packed.first_halt
#print axioms DFVS.Indexed.Packed.stack_cost
#print axioms DFVS.Indexed.ArrayStack.peak
#print axioms DFVS.Indexed.Buckets.load_space
#print axioms DFVS.Indexed.Certificate.good_iff
#print axioms DFVS.Indexed.Limb.run_spec
#print axioms DFVS.Indexed.Limb.serial_from_scratch
#print axioms DFVS.Indexed.Packed.capped_spec
#print axioms DFVS.Indexed.Packed.capped_clock

#check DFVS.Indexed.RecControl.solve_spec
#print axioms DFVS.Indexed.RecControl.first
#print axioms DFVS.Indexed.RecControl.solve_spec
#print axioms DFVS.Indexed.RecControl.root_space
#print axioms DFVS.Indexed.RecControl.exact_count
#print axioms DFVS.Indexed.Relax.initial
#print axioms DFVS.Indexed.Relax.room_lt
#print axioms DFVS.Indexed.Relax.leaves_eq
