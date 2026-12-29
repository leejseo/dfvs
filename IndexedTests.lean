import DFVS.RamDriver
import DFVS.RamFlow
import DFVS.RamPacked
import DFVS.RamLimb

/-!
Executable tests for the indexed solver. Run with
`./runlean --run IndexedTests.lean` after building the library.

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

/-- Compare the bucket loader against the original arc list, independently
of its output order. Check every pair and the exact transition count. -/
def checkBuckets {n : Nat} (es : Arcs n) : IO Unit := do
  let (d,t) := (Buckets.load n es).eval
  if t != 8*n + 2*es.length + 11 || d.vs != (List.finRange n).reverse ||
      d.es.length != es.eraseDups.length || !(es.all d.es.contains) then
    throw (IO.userError s!"Bucket mismatch on {repr es}, got {repr d.es} at {t}")

/-- Inspect the returned vector directly, including every repeated arc. -/
def validRanks {n : Nat} (es : Arcs n) (z : Vector Nat n) : Bool :=
  z.toArray.all (fun a => decide (a ≤ 2*n+2)) && es.all fun (u,v) =>
    z.get u == 0 || z.get v == 0 || decide (z.get v < z.get u)

/-- Reordering arcs can change the answer in a tie. Check optimality by
independent enumeration and compare the array driver with its program. -/
def checkPacked {n : Nat} (es : Arcs n) (k opt : Nat) : IO Unit := do
  let (ans,steps) := Packed.solve n es k
  let (expect,time) := (Packed.program n es k).eval
  if ans != expect || steps != time || steps == 0 then
    throw (IO.userError s!"Array dispatch mismatch for n={n}, budget={k}, arcs={repr es}")
  let ok := match ans with
    | none => decide (k < opt)
    | some z =>
      let mask := fun i => z.get i == 0
      decide (opt ≤ k) && (z.toArray.filter (· == 0)).size == opt &&
        validRanks es z && acyclic es mask
  unless ok do
    throw (IO.userError s!"Invalid certificate for n={n}, budget={k}, arcs={repr es}, optimum={opt}, result={repr ans}")

/-- Ties between minimum witnesses are allowed. Verify both cardinality
and feasibility of the mask actually returned, and all infeasibility claims. -/
def check (n : Nat) (es : Arcs n) (budgets : List Nat) : IO Nat := do
  checkBuckets es
  let opt := minimum es
  for k in budgets do
    checkPacked es k opt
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

def checkFrames : List Nat → ArrayStack.Machine 2 Nat → Nat → Bool
  | [], .done answer, cells => answer == 42 && cells == 9
  | [], _, _ => false
  | want :: rest, s, cells =>
    let high := Control.ones 2
    (ArrayStack.sp s).val == want &&
      checkFrames rest (ArrayStack.tickAt high s) (cells + ArrayStack.cellOps high 1 1 1 s)

/-- The deepest point of this program has three live return frames.
At w=2 the all-ones pointer permits depth three.
At w=1 the second call must fail before modifying the array. -/
def checkArrayStack : IO Unit := do
  let term : Code Nat := .call
    (.call (.call (.ret 7) (fun i : Nat => .ret (i == 7)))
      (fun b : Bool => .ret (if b then 12 else 0 : Nat))) (fun i => .ret (i+30))
  unless checkFrames [0,1,2,3,2,1,0] (ArrayStack.start 2 term) 0 do
    throw (IO.userError "Array stack failed to return through three frames")
  let small := ArrayStack.tickAt (Control.ones 1) (α := Nat)
  match small (small (ArrayStack.start 1 term)) with
  | .overflow => pure ()
  | _ => throw (IO.userError "Expected array stack overflow")

def checkSerial {w q L : Nat} {α : Type} (one : Limb.Digits q L) :
    Nat → WordRAM.State w α → Limb.Digits q L × Limb.State q L → Bool
  | 0, _, _ => true
  | t+1, s, z =>
    let z' := (Limb.serialStep one)^[L] z
    let s' := WordRAM.stepAt (Control.ones w) s
    let number := z'.1.toArray.foldr (fun v acc => v.toNat + (2^q)*acc) 0
    number == s'.1.val && z'.2.cursor.val == 0 && checkSerial one t s' z'

/-- Exhaust all sums in three base-four digits with dirty output cells.
Observe every cursor and recover the integer directly from the digits. -/
def checkLimbs : IO Unit := do
  for a in [:64] do
    for b in [:64] do
      let x := Limb.encode 2 3 a
      let y := Limb.encode 2 3 b
      let mut s := Limb.start (Limb.encode 2 3 63)
      for i in [:3] do
        if s.cursor.val != i then throw (IO.userError "Wrong limb cursor")
        s := Limb.step x y s
      let result := s.out.toArray.foldr (fun v z => v.toNat + 4*z) 0
      if s.cursor.val != 3 || result != (a+b)%64 || s.carry.toNat != (a+b)/64 then
        throw (IO.userError s!"Carry error adding {a} and {b}")
  let empty : Limb.Digits 3 0 := #v[]
  let e := Limb.run empty empty empty
  if e.cursor.val != 0 || e.carry.toNat != 0 then
    throw (IO.userError "Empty addition changed the carry")
  -- Q=4, so the 64th increment propagates through two base-eight limbs.
  let size : Size := ⟨1,2,0⟩
  let L := Limb.count size
  let r := Limb.width size
  unless L == 285 && r == 3 do throw (IO.userError "Unexpected serial layout")
  let dirty := Vector.replicate L (BitVec.ofNat r 7)
  let seed := Limb.initStep^[L] (Limb.seed dirty dirty)
  let p := WordRAM.execute (n := 1) [(0,0),(0,0)] 0 (fun _ => DFVS.RamAddress.bit 1 true)
  let w := WordRAM.boot p (WordRAM.emptyBank size.bits)
  unless checkSerial seed.ones 65 w (seed.zeros,Limb.start dirty) do
    throw (IO.userError "Serial counter mismatch")

end IndexedTests

open IndexedTests DFVS.Indexed in
def main : IO Unit := do
  checkArrayStack
  checkLimbs
  let large := Packed.capped 2 [(0,1),(1,0)] (10^30)
  unless large == Packed.solve 2 [(0,1),(1,0)] 2 && large.1.isSome do
    throw (IO.userError "Budget clipping mismatch")
  if validRanks (n := 2) [(0,1)] #v[1,2] ||
      validRanks (n := 2) [(0,0)] #v[1,0] || validRanks (n := 1) [] #v[5] then
    throw (IO.userError "Expected rejection of malformed ranks")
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
  IO.println s!"Indexed DFVS, direct-address and certificate solvers passed {count} graph-budget cases. Bucket loading, recursive splitting, residual cancellation, both stacks, a clipped budget, 4096 limb sums and 65 serial increments passed."
