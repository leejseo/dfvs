import Solve

/-!
End-to-end tests of the fixed search program. The test oracle tries every
subset and repeatedly deletes sinks. It reads the original list of arcs,
independently of the machine encoding, the rank construction and the DFS.
-/
namespace DFVS.Flat.Search
open Cslib.WordRAM
namespace Tests

abbrev Arcs (n : ℕ) := List (Fin n × Fin n)

variable {n : ℕ}

/-- If any vertices remain after n rounds, each has an outgoing arc to
a remaining vertex, so following these arcs eventually repeats a vertex. -/
private def acyclic (es : Arcs n) (deleted : Fin n → Bool) : Bool := Id.run do
  let mut live := (List.finRange n).filter fun v => !deleted v
  for _ in [:n] do
    live := live.filter fun v => es.any fun (a,b) => a == v && live.contains b
  return live.isEmpty

private def minimum (es : Arcs n) : ℕ := Id.run do
  let mut best := n + 1
  for bits in [:2^n] do
    let deleted := fun v : Fin n => bits.testBit v.val
    if acyclic es deleted then
      best := min best ((List.finRange n).filter deleted).length
  return best

private def valid (es : Arcs n) (opt : ℕ) (z : Vector ℕ n) : Bool :=
  (z.toList.filter (· == 0)).length == opt &&
    acyclic es (fun v => z.get v == 0) &&
    z.toArray.all (fun a => decide (a ≤ 2*n+2)) &&
    es.all fun (u,v) => z.get u == 0 || z.get v == 0 || decide (z.get u > z.get v)

/-- Compare both possible halts and instruction counts with the CSLib
interpreter. Check that one instruction less is insufficient. -/
private def replay (es : Arcs n) (k steps : ℕ) (success : Bool) : IO Unit := do
  let runWith := fun fuel => run (Flat.width n es.length) code fuel (.init (input es k))
  let expected := some ((if success then 1 else 0),steps)
  let actual := runWith (cost n es.length k)
  unless actual == expected && (runWith (steps-1)).isNone do
    throw (IO.userError s!"Wrong halt for n={n}, arcs={repr es}, k={k}, expected {expected}, got {actual}")

private def check (n : ℕ) (es : Arcs n) (budgets : List ℕ) : IO Unit := do
  let opt := minimum es
  if opt > n then throw (IO.userError "Reference rejected deletion of all vertices")
  for k in budgets do
    let (ans,t) := solve es k
    let ok := match ans with
      | some z => decide (opt ≤ k) && valid es opt z
      | none => decide (k < opt)
    let sharp := beforeHalt n es.length k + 1
    unless ok && 0 < t && t ≤ sharp && sharp ≤ cost n es.length k do
      throw (IO.userError s!"n={n}, arcs={repr es}, k={k}, optimum={opt}, result={repr ans}, time={t}")
    if n ≤ 2 then replay es k t ans.isSome

private def graph2 (bits : ℕ) : Arcs 2 :=
  ([(0,0),(0,1),(1,0),(1,1)] : Arcs 2).filter fun (u,v) => bits.testBit (2*u.val+v.val)

-- With one loop the test starting at 12 raises the rank three times,
-- then rejects in 3*14+11 steps. The reset costs nine. At budget zero
-- the final return takes eight, so the halt is at 13+53+9+8 = 83.
-- At budget one the second round ends after the vertex is deleted.
private def exactTimes : IO Unit := do
  let loop : Arcs 1 := [(0,0)]
  unless solve (n := 0) [] 0 == (some #v[],12) &&
      solve loop 0 == (none,83) && solve loop 1 == (some #v[0],166) do
    throw (IO.userError "Unexpected exact halt time on the empty graph or one loop")
  check 1 loop [0,1]

def runTests : IO Unit := do
  exactTimes
  check 0 [] [0,10^30]
  check 1 [(0,0),(0,0)] [0,1,10^30]
  for bits in [:16] do
    check 2 (graph2 bits) [0,1,2,10^30]
  -- A long acyclic path forces repeated scans with no deletions.
  check 6 [(0,1),(1,2),(2,3),(3,4),(4,5)] [0,10^30]
  -- The only single-vertex solution lies on all three cycles.
  check 5 [(0,4),(4,0),(1,4),(4,2),(2,1),(3,4),(4,3),(4,3)] [0,1,2]
  -- Two disjoint cycles joined by an arc require two deletions.
  check 5 [(0,1),(1,0),(1,2),(2,3),(3,4),(4,2)] [1,2]
  -- All orders tied at the minimum are acceptable.
  check 3 [(0,1),(1,0),(1,2),(2,1),(2,0),(0,2)] [1,2,3]
  -- The last mask is the only feasible one.
  check 3 [(0,0),(1,1),(2,2)] [2,10^30]
  IO.println "Fixed search passed 64 two-vertex cases, empty and loop inputs, and 12 larger cases."

/-- Optional longer test, independent of the ordinary smoke tests. -/
def three : IO Unit := do
  let pairs := (List.finRange 3).flatMap fun u => (List.finRange 3).map fun v => (u,v)
  for bits in [:512] do
    let arcs := pairs.filter fun (u,v) => bits.testBit (3*u.val+v.val)
    check 3 arcs [0,1,2,3]
  IO.println "All 2048 graph-budget pairs passed."

end Tests
end DFVS.Flat.Search

def main : List String → IO Unit
  | [] => DFVS.Flat.Search.Tests.runTests
  | ["--three"] => DFVS.Flat.Search.Tests.three
  | _ => throw (IO.userError "Usage: lean --run frontier/SearchTests.lean [--three]")
