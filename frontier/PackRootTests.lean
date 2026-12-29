import PackRoot

/-! Run the entire packer with zeroed registers on the actual input format. -/
namespace DFVS.Flat.PackRoot.Tests
open Cslib.WordRAM

private def check {n : ℕ} (es : List (Fin n × Fin n)) (k : ℕ) : IO Unit := do
  let m := es.length
  let q := n+m+1
  let w := Slots.width q
  let s : State 6 := State.init (InitControl.input es k)
  let ticks := 7*n+24*m+41
  let endV := 8*q+2*n
  unless run w program ticks s == some (endV,ticks) &&
      (run w program (ticks-1) s).isNone do
    throw (IO.userError s!"Wrong packing time or return for n={n}, m={m}, k={k}")
  let mut z := s
  for _ in [:ticks-1] do
    match step w program z with
    | .next t => z := t
    | .halt _ => throw (IO.userError s!"Early halt at {z.pc}")
    | .fault => throw (IO.userError s!"Fault at {z.pc}")
  unless z.pc == 56 && z.data.regs 2 == n && z.data.regs 3 == n &&
      z.data.regs 4 == endV do throw (IO.userError "Wrong final packing cursors")
  let arcs := es.flatMap fun (a,b) => [a.val,b.val]
  let records := ((List.range n).flatMap fun x => [x,x]) ++ arcs
  for i in [:16*q+1] do
    let expect := if 8*q ≤ i && i < 8*q+records.length then records[i-8*q]!
      else if 14*q ≤ i && i < 14*q+arcs.length then arcs[i-14*q]!
      else s.data.mem i
    unless z.data.mem i == expect do
      throw (IO.userError s!"Bad word at {i} for n={n}, m={m}, k={k}")

def runTests : IO Unit := do
  let tests := [0,1,2,3,4,5,6,7,8,2^48]
  for k in tests do
    check (n := 0) [] k
    check (n := 7) [] k
    check (n := 1) [(0,0)] k
    -- With b=n, the final and initial arc blocks coincide, overlap in
    -- either direction, or are disjoint. All preserve the input order.
    check (n := 3) [(2,0),(1,1)] k
    check (n := 3) [(2,0),(1,1),(0,1)] k
    check (n := 5) [(4,0),(0,3),(2,4)] k
    check (n := 8) [(6,4),(2,3)] k
    check (n := 2) [(1,0),(1,0),(0,1),(0,0),(1,1),(0,1)] k
  IO.println s!"Word-RAM root packing passed {8*tests.length} complete input runs."

end DFVS.Flat.PackRoot.Tests

def main : IO Unit := DFVS.Flat.PackRoot.Tests.runTests
