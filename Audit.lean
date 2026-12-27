import DFVS
import Lean

/-! Check the axiom dependencies of project declarations, including
private declarations. Print the public interface of the main results. -/
open Lean Elab Command
#check DFVS.theorem1
#check DFVS.theorem2
#check DFVS.corollary10
#check DFVS.proposition9
#check DFVS.card_candidate_sharp
#check DFVS.candidate_singleton_max
#print axioms DFVS.theorem1
#print axioms DFVS.theorem2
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

/- Inspect the definition bodies reachable from the two algorithms, without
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

  let required := [`DFVS.dfvs, `DFVS.Recursive.measuredSearch, `DFVS.Recursive.meteredSplit,
    `DFVS.Compression.measuredOracle, `DFVS.Compression.measuredCall, `DFVS.Profile.metered,
    `DFVS.Cut.activeFilter, `DFVS.fastCandidate, `DFVS.Scan.positive, `DFVS.Scan.run,
    `DFVS.Flow.Network.augment, `DFVS.Flow.Network.decideCanSend, `DFVS.Flow.Network.numbering,
    `DFVS.SCC.rank, `DFVS.Cycle.pivot, `DFVS.Cycle.decideFVS, `DFVS.decideAccept,
    `DFVS.Recursive.Order.fromTables]
  for name in required do
    unless checked.contains name do
      throwError "Missing implementation {name} in {root}"
  let forbidden := [`DFVS.Cut.farQuery, `DFVS.Cut.smallSides, `DFVS.Cut.gateSides,
    `DFVS.Cut.smallFilter, `DFVS.Recursive.finiteSelector, `DFVS.candidate,
    `DFVS.results, `DFVS.Reach, `DFVS.front, `DFVS.Flow.Network.Numbering.side]
  for name in forbidden do
    if checked.contains name then
      throwError "Unexpected reference to {name} in {root}"
  logInfo m!"{root} implementation checks passed ({required.length} required, {forbidden.length} excluded)"

run_cmd liftCoreM do
  checkAlgorithm `DFVS.dfvs
  checkAlgorithm `DFVS.dfas
