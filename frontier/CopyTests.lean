import Copy

/-! Run the seven instructions in the CSLib interpreter. -/
namespace DFVS.Flat.Copy.Tests
open Cslib.WordRAM

/-- Distinct initial words at the sixteen four-bit addresses. -/
private def memory (a : ℕ) := (5*a+9) % 16

private def advance (w ticks : ℕ) (s : State 6) : IO (State 6) := do
  let mut q := s
  for _ in [:ticks] do
    match step w program q with
    | .next t => q := t
    | .halt _ => throw (IO.userError s!"Unexpected halt at pc {q.pc}")
    | .fault => throw (IO.userError s!"Unexpected fault at pc {q.pc}")
  return q

private def check (w i j n : ℕ) : IO Unit := do
  let s : State 6 := ⟨0,(entry memory i j n).data⟩
  let steps := 6*n+2
  unless run w program steps s == some (j+n,steps) &&
      (run w program (steps-1) s).isNone do
    throw (IO.userError s!"Incorrect time or return value for i={i}, j={j}, n={n}")
  let q ← advance w (steps-1) s
  unless q.pc == 6 && q.data.regs 2 == i+n && q.data.regs 3 == i+n &&
      q.data.regs 4 == j+n do throw (IO.userError "Incorrect final cursors")
  for a in [:2^w] do
    let expected := if j ≤ a && a < j+n then memory (i+(a-j)) else memory a
    unless q.data.mem a == expected do
      throw (IO.userError s!"Wrong memory cell at {a} for i={i}, j={j}, n={n}")

def runTests : IO Unit := do
  let mut cases := 0
  for i in [:16] do
    for j in [:16] do
      for n in [:16] do
        if i+n < 16 && j+n < 16 && (i+n ≤ j || j+n ≤ i) then
          check 4 i j n
          cases := cases+1
  -- The final store at 15 succeeds. The following cursor increment faults.
  let s : State 6 := ⟨0,(entry memory 0 14 2).data⟩
  let q ← advance 4 10 s
  unless q.pc == 4 && q.data.mem 15 == memory 1 do
    throw (IO.userError "Did not reach the last destination increment")
  match step 4 program q with
  | .fault => pure ()
  | _ => throw (IO.userError "Expected a cursor overflow at 16")
  check 5 0 14 2
  IO.println s!"Word-RAM copy passed {cases} disjoint four-bit placements and the cursor boundary test."

end DFVS.Flat.Copy.Tests

def main : IO Unit := DFVS.Flat.Copy.Tests.runTests
