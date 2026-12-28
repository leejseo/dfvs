import DFVS.RamDriver
import DFVS.RamFlow

/-!
Executable tests for the indexed solver. Run with
`./runlean --run IndexedTests.lean` after building DFVS.RamDriver.

The reference works directly on the given list, including repeated
occurrences. It searches closed walks of lengths 1 through n and tries
each deletion mask. It shares no cycle or cut routine with the solver.
-/
namespace IndexedTests
open DFVS.Indexed

abbrev Arcs (n : Nat) := List (Fin n × Fin n)

/-- The current vertex and the fixed start are both undeleted. -/
def returns {n : Nat} (es : Arcs n) (deleted : Fin n → Bool) (start : Fin n) :
    Nat → Fin n → Bool
  | 0, _ => false
  | steps+1, v => es.any fun e =>
    e.1 == v && !deleted e.2 && (e.2 == start || returns es deleted start steps e.2)

/-- A shortest positive closed walk is a cycle of length at most n. -/
def acyclic {n : Nat} (es : Arcs n) (deleted : Fin n → Bool) : Bool :=
  (List.finRange n).all fun v => deleted v || !(returns es deleted v n v)

/-- Deleting every vertex gives a feasible upper bound, even at n = 0. -/
def minimum {n : Nat} (es : Arcs n) : Nat := Id.run do
  let mut best := n
  for i in [:2^n] do
    let x := fun v : Fin n => i.testBit v.val
    if acyclic es x then
      best := min best ((List.finRange n).filter x).length
  return best

/-- Ties between minimum witnesses are allowed. Verify both cardinality
and feasibility of the mask actually returned, and all infeasibility claims. -/
def check (n : Nat) (es : Arcs n) (budgets : List Nat) : IO Nat := do
  let opt := minimum es
  for k in budgets do
    let (answer,time) := (dfvs n es k).eval
    let (physical,steps) := WordRAM.solve n es k
    let vertices := fun y : Option (Mask (Fin n)) => y.map fun x => (List.finRange n).filter x
    let extra := if answer.isSome then 2*n+4 else 2
    if vertices physical != vertices answer || steps != time+extra then
      throw (IO.userError s!"Dispatch mismatch for n={n}, arcs={repr es}, budget={k}, steps={steps}")
    let ok : Bool := match answer with
      | none => decide (k < opt)
      | some x => decide (opt ≤ k) && ((List.finRange n).filter x).length == opt && acyclic es x
    if !ok || time == 0 then
      let out := answer.map fun x => (List.finRange n).filter x
      throw (IO.userError s!"n={n}, arcs={repr es}, budget={k}, optimum={opt}, output={repr out}, steps={time}")
  return budgets.length

def graph2 (z : Nat) : Arcs 2 :=
  [(0,0),(0,1),(1,0),(1,1)].filter fun e => z.testBit (2 * e.1.val + e.2.val)

/-- Two separated cyclic components require a recursive call on a
nonempty child at positive budget. Check that the sample exercises it. -/
def splitWitness : IO Unit := do
  let es : Arcs 4 := [(0,0),(2,2),(2,3)]
  let d := (Data.load 4 es).val
  let recurses := match (d.split 1).val with
    | none => false
    | some p => d.vs.any fun v => p.A v || p.B v
  if !recurses then
    throw (IO.userError "Expected a nonempty recursive subproblem")

/-- In this wire order, the first path uses 0→1→2→3. The next
augmentation has to cancel 1→2 before leaving 1 along 1→3. -/
def crossing : DFVS.Flow.Network (Fin 4) (Fin 6) where
  src := 0
  dst := 3
  tail i := [0,0,1,1,2,3].get i
  head i := [1,2,2,3,3,0].get i
  cap i := [1,1,2,1,1,1].get i

open DFVS.RamFlow in
def checkCancellation : IO Unit := do
  let vs : List (Fin 4) := [0,1,2,3]
  let es : List (Fin 6) := [1,0,3,2,4,5]
  let values := fun f : Fin 6 → Nat => (List.finRange 6).map f
  let part := run crossing vs es (fun _ => 0) 1 blank
  let first := part.2.2.flow
  if !(match part.2.1 with | .halt false => true | _ => false) ||
      values first != [1,0,1,0,1,0] then
    throw (IO.userError s!"Unexpected first path or budget decision, flow={values first}")
  let back := reach crossing.reverse vs es first
  if !(vs.all fun v => (back v).isSome) then
    throw (IO.userError "Reverse residual marks missed the cancellation path")
  match solveWith crossing vs es 2 with
  | none => throw (IO.userError "Two units of flow should be feasible")
  | some z =>
    let forward := vs.filter fun v => (z.parent v).isSome
    let rev := reach crossing.reverse vs es z.flow
    let backward := vs.filter fun v => (rev v).isSome
    if values z.flow != [1,1,0,1,1,0] || forward != [0] || backward != [3] then
      throw (IO.userError s!"Flow={values z.flow}, source marks={forward}, sink marks={backward}")

/-- Exercise real dispatch, including both kinds of stale memory and
the overflow branch at an intentionally insufficient width. -/
def checkStack : IO Unit := do
  let m : DFVS.RamAddress.Scratch 1 := fun _ => DFVS.RamAddress.bit 1 true
  let old (w : Nat) : Control.Bank w := fun _ => Control.frame (fun x : Nat => Code.ret (x+37))
  for k in [:2] do
    let p := WordRAM.execute [(0,0),(0,0)] k m
    let step := WordRAM.stepAt (Control.ones 16) (α := Option (DFVS.RamAddress.Scratch 1))
    let before := step^[p.time-1] (WordRAM.boot p (old 16))
    let after := step before
    let ok := match before.2, after.2 with
      | .run .., .done none => k == 0
      | .run .., .done (some t) => k == 1 && WordRAM.fetch t 0
      | _, _ => false
    if !ok || after.1.val != p.time then
      throw (IO.userError s!"Dispatch or physical bank failed at budget {k}")
    let tiny := WordRAM.stepAt (Control.ones 0) (WordRAM.boot p (old 0))
    match tiny.2 with
    | .overflow => pure ()
    | _ => throw (IO.userError "One-cell stack should overflow on the first call")

end IndexedTests

open IndexedTests in
def main : IO Unit := do
  checkCancellation
  checkStack
  splitWitness
  let mut count := 0
  count := count + (← check 0 [] [0])
  count := count + (← check 1 [] [0,1])
  count := count + (← check 1 [(0,0),(0,0)] [0,1])
  for z in [:16] do
    count := count + (← check 2 (graph2 z) [0,1,2])
  count := count + (← check 3 [(0,1),(1,2),(0,1),(0,2)] [0,1])
  count := count + (← check 3 [(0,1),(1,2),(2,0)] [0,1])
  count := count + (← check 3 [(1,2),(2,1),(0,1),(1,0),(1,0)] [0,1])
  count := count + (← check 3 [(0,0),(1,1),(2,2)] [2])
  count := count + (← check 4 [(0,0),(2,2),(2,3)] [1,2])
  count := count + (← check 4 [(0,1),(1,0),(2,3),(3,2)] [0,1])
  count := count + (← check 4 [(0,1),(1,2),(2,3),(3,0),(3,0)] [0,1])
  count := count + (← check 4 [(2,1),(2,0),(1,0)] [0,2])
  IO.println s!"Indexed DFVS and the first-halt driver passed {count} graph-budget cases, a recursive split, residual cancellation and finite-stack dispatch."
