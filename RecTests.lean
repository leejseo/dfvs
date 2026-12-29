import DFVS.RamRec
import DFVS.RamBuckets

/-!
Executable checks for the explicit recursive controller.
Run with ./runlean --run RecTests.lean after building the library.
-/
namespace RecTests
open DFVS.Indexed RecControl

def leaf : List Tag := [.leaf,.halt]
def fork : List Tag := [.fork,.leaf,.right,.leaf,.join,.halt]
def nested : List Tag :=
  [.fork,.fork,.leaf,.right,.leaf,.join,.right,.leaf,.join,.halt]

def replay {V : Type} (F : ℕ) :
    List Tag → Machine V → ℕ → Except String (Answer V × ℕ)
  | [], .done x, elapsed => .ok (x,elapsed)
  | [], _, _ => .error "expected halt"
  | want :: tags, state, elapsed =>
    let actual := tag state
    if actual != want || state.height > F then
      .error s!"expected {repr want}, got {repr actual}, height={state.height}"
    else replay F tags (tick state) (elapsed + control state + primitive state)

/-- Compare the returned mask and the sum of actual primitive and control
charges with the original program, and check the exact control events. -/
def check (n : ℕ) (es : List (Fin n × Fin n)) (k : ℕ)
    (expected : Option (List (Fin n))) (tags : List Tag) (both := false) : IO Unit := do
  let d := (Buckets.load n es).val
  let hd := Buckets.load_valid n es
  let t := root d hd k
  let (ans,count) := RecControl.solve d hd k
  let (indexed,time) := (@Data.solveValid _ hd.dictionary _ d hd oracleFree k).eval
  let vertices := fun x : Answer (Fin n) => x.map (List.finRange n).filter
  let label := s!"n={n}, arcs={repr es}, k={k}"
  if vertices ans != expected || vertices indexed != expected then
    throw (IO.userError s!"{label}, got {repr (vertices ans)}, indexed {repr (vertices indexed)}")
  if both then
    match branch t with
    | .leaf _ => throw (IO.userError s!"{label}, expected a split")
    | .fork _ a b =>
      if a.d.vs.isEmpty || b.d.vs.isEmpty then
        throw (IO.userError s!"{label}, expected two nonempty children")
  match replay t.fuel tags (start t) (prelude d) with
  | .ok (x,elapsed) =>
    if vertices x != expected || count != tags.length || elapsed != time then
      throw (IO.userError s!"{label}, control steps={count}, total={elapsed}, indexed time={time}")
  | .error msg => throw (IO.userError s!"{label}, {msg}")

end RecTests

open RecTests in
def main : IO Unit := do
  check 0 [] 0 (some []) leaf
  check 3 [(1,2),(0,1),(1,2)] 0 (some []) fork
  check 1 [(0,0)] 0 none leaf
  check 1 [(0,0),(0,0)] 1 (some [0]) fork
  check 2 [(0,0),(1,1)] 2 (some [0,1]) nested
  -- Both children are cyclic. A failed left child still leads to the right child.
  check 4 [(0,1),(1,0),(0,2),(2,2),(3,0),(3,3)] 1 none fork true
  IO.println "Recursive control passed 6 cases, including a nested split and two nonempty children."
