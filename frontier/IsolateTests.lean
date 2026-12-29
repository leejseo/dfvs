import Isolate

/-!
Exercise the entire descent in the CSLib interpreter. The reference uses
the endpoint numbers and the literal isolation order, independently of
the indexed algorithm and of the machine's cursor arithmetic.
-/
namespace DFVS.Flat.Isolate.Tests
open Cslib.WordRAM

private def finalState : ℕ → State 11 → State 11
  | 0, z => z
  | fuel+1, z =>
    match step 8 program z with
    | .next y => finalState fuel y
    | _ => z

private abbrev Edges := List (ℕ × ℕ)

-- Keys are sparse. Keep a second occurrence of 7→11 to test stability.
private def arcs : Edges :=
  [(7,11),(3,3),(11,23),(23,7),(23,23),(3,7),(7,11),(7,3)]

private def block (b : ℕ) (es : Edges) :=
  (b+1+2*es.length) :: es.flatMap fun (u,v) => [u,v]

private def output (start stride : ℕ) (L : List ℕ) (es : Edges) :
    List (List ℕ) × ℕ := Id.run do
  let mut slots := [block start es]
  let mut t := 2
  let mut E := es
  for x in L do
    t := t+10
    for (u,v) in E do
      t := t + (if u == x then 6 else if v == x then 7 else 12)
    E := E.filter fun (u,v) => u != x && v != x
    slots := slots ++ [block (start+stride*slots.length) E]
  return (slots,t)

private def check (b C : ℕ) (L : List ℕ) (es : Edges) : IO Unit := do
  let M : Induce.Mem := fun z =>
    if z < b then ([11,11,3,3,23,23,7,7] ++ L).getD z 255
    else (block b es).getD (z-b) 255
  let x : State 11 := ⟨0,(entry M 8 L.length b C).data⟩
  let (slots,t) := output b C L es
  let fuel := L.length*(12*es.length+10)+2
  let actual := run 8 program fuel x
  let expected := some (b+L.length*C,t)
  unless actual == expected && (run 8 program (t-1) x).isNone do
    throw (IO.userError s!"For order {L} expected {expected}, got {actual}")
  let z := finalState fuel x
  for i in [:256] do
    let expectedWord := if i < b then M i
      else (slots.getD ((i-b)/C) []).getD ((i-b)%C) 255
    if z.data.mem i != expectedWord then
      throw (IO.userError s!"Wrong slot or frame at {i} for {L}, expected {expectedWord}, got {z.data.mem i}")

def runTests : IO Unit := do
  -- All orders, then a repetition, exact capacity and empty cases.
  for L in [11,3,23,7].permutations do
    check 24 19 L arcs
  check 24 17 [11,23,11,3,7] arcs
  check 12 17 [3,7,11,23] arcs
  check 24 17 [] arcs
  check 12 1 [23,7,3,11] []
  check 8 1 [] []
  IO.println "Isolation passed 24 orders and five boundary cases, with exact times and all 256 cells checked."

end DFVS.Flat.Isolate.Tests

def main : IO Unit := DFVS.Flat.Isolate.Tests.runTests
