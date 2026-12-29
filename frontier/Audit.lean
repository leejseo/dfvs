import Frontier
import Stack
import Lean

/-! Check the local proofs and the dependency slice used to define the machine. -/
open Lean Elab Command

run_cmd liftCoreM do
  let header := (← getEnv).header
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if [`Cslib, `CslibFrontier, `Frontier, `Stack].any (·.isPrefixOf mod) then
      modules := modules + 1
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless permitted.contains ax do
            throwError "Unexpected axiom {ax} in {name}"
        checked := checked + 1
  unless modules == 14 do throwError "Unexpected module count {modules}"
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
