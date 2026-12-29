import Merge

/-! Sparse live keys, overlapping masks, dirty child and output slots. -/
namespace DFVS.Flat.Merge.Tests
open Cslib.WordRAM

/-- Keep the final state so that the test can inspect every word.
The CSLib interpreter independently reports the halt bit and time. -/
private def finalState : ℕ → State 18 → State 18
  | 0, z => z
  | fuel+1, z =>
    match step 6 program z with
    | .next t => finalState fuel t
    | _ => z

-- Banks A, B, S, x, y have capacity five. Only keys 4,1,3 occur in
-- the parent. Key 1 belongs to both children. Non-live words are 42.
private def memory (i : ℕ) : ℕ :=
  if i < 40 then
    [42,1,42,0,1, 42,1,42,0,0, 42,0,42,1,0, 42,0,42,42,1, 42,1,42,42,42].getD i 42
  else [4,4,1,1,3,3].getD (i-40) 42

private def check (l r : Bool) (answer steps : ℕ) : IO Unit := do
  let d : Indexed.Data (Fin 3) := ⟨[0,1,2],[]⟩
  let x : State 18 := ⟨0,(entry memory d 5 40 l r).data⟩
  let result := run 6 program 76 x
  unless result == some (answer,steps) && (run 6 program (steps-1) x).isNone do
    throw (IO.userError s!"Wrong merge halt for flags {l},{r}: {result}")
  let out := [42,0,42,0,1, 42,1,42,0,0, 42,1,42,1,1]
  let z := finalState 76 x
  for i in [:64] do
    let expected := if answer == 1 && 25 ≤ i && i < 40 then out.getD (i-25) 42 else memory i
    if z.data.mem i != expected then
      throw (IO.userError s!"Merge mismatch at {i}, flags {l},{r}, expected {expected}, got {z.data.mem i}")

def runTests : IO Unit := do
  check true true 1 70
  check false true 0 2
  check true false 0 3
  check false false 0 2
  IO.println "Merge passed all four flag cases on sparse keys, including dirty cells, frame and exact times."

end DFVS.Flat.Merge.Tests

def main : IO Unit := DFVS.Flat.Merge.Tests.runTests
