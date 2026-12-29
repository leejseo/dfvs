import Raw

/-! Test the fixed program from the standard input. -/
namespace DFVS.Flat.Dedup.Tests
open Cslib.WordRAM

private def advance {r : ℕ} (w : ℕ) (p : Program .standard r) (start : State r)
    (ticks : ℕ) : IO (State r) := do
  let mut s := start
  for _ in [:ticks] do
    match step w p s with
    | .next y => s := y
    | .halt _ => throw (IO.userError s!"Early halt at pc {s.pc}")
    | .fault => throw (IO.userError s!"Fault at pc {s.pc}")
  return s

private def check {n : ℕ} (es : List (Fin n × Fin n)) (k : ℕ) : IO Unit := do
  let m := es.length
  let q := n+m+1
  let w := Slots.width q
  let start : State 13 := State.init (input es k)
  let mut xs := []
  for z in es do
    unless xs.contains z do xs := xs ++ [z]
  let ticks := 10*m+7*xs.length+14
  unless run w program ticks start == some (xs.length,ticks) &&
      (run w program (ticks-1) start).isNone do
    throw (IO.userError s!"Incorrect length or time for n={n}, m={m}, k={k}")
  let s ← advance w program start (ticks-1)
  let e := 4+2*m
  let out := xs.flatMap fun (u,v) => [u.val,v.val]
  unless s.pc == 29 && s.data.regs 6 == e && s.data.regs 7 == e+out.length &&
      s.data.regs 8 == xs.length do throw (IO.userError "Wrong final cursors")
  for i in [:16*q+n*n+1] do
    let val :=
      if e ≤ i && i < e+out.length then out[i-e]!
      else if 16*q ≤ i then
        (xs.any fun (u,v) => 16*q+u.val*n+v.val == i).toNat
      else start.data.mem i
    unless s.data.mem i == val do
      throw (IO.userError s!"Incorrect word at {i} for n={n}, m={m}, k={k}")

  -- Pass the scan memory to the copy loop, and then the diagonal loop.
  let target := 8*q+2*n
  let B ← advance w Copy.program ⟨0,(Copy.entry s.data.mem e target out.length).data⟩
    (6*out.length+1)
  let .halt last := step w Copy.program B | throw (IO.userError "Missing copy halt")
  unless last == target+out.length do throw (IO.userError "Wrong end of arc records")
  let C ← advance w PackRoot.program (Raw.diagonal q n B.data.mem) (7*n+1)
  let .halt first := step w PackRoot.program C | throw (IO.userError "Missing diagonal halt")
  unless first == target do throw (IO.userError "Wrong end of vertex records")
  let records := ((List.range n).flatMap fun u => [u,u]) ++ out
  for x in records, i in [:records.length] do
    unless C.data.mem (8*q+i) == x do throw (IO.userError s!"Bad graph word {i}")
  let .halt count := step w program s | throw (IO.userError "Missing scan halt")
  let head := [s.data.mem 1,count,s.data.mem 3]
  let ctl ← advance (InitControl.width n count) InitControl.program
    (State.init head) (InitControl.count n)
  let initial := (InitControl.regs ctl.data.mem 0 (min k n) (n+xs.length+min k n+1)
    (decide (n = 0)).toNat).data
  unless ctl.pc == 12 && (List.finRange 12).all (fun i => ctl.data.regs i == initial.regs i) do
    throw (IO.userError "Wrong controller entry after deduplication")

def runTests : IO Unit := do
  check (n := 0) [] 0
  check (n := 7) [] (2^48)
  check (n := 1) (List.replicate 12 (0,0)) 2
  check (n := 13) [(12,12),(0,12),(12,0),(0,0),(0,12),(0,1),(12,12)] (2^48)
  let arcs := (List.finRange 2).flatMap fun u => (List.finRange 2).map (fun v => (u,v))
  let mut cases := 4
  for x in arcs do
    for y in arcs do
      for z in arcs do
        for t in arcs do
          check [x,y,z,t] (cases%4)
          cases := cases+1
  IO.println s!"Word-RAM deduplication, graph packing and controller setup passed {cases} input runs."

end DFVS.Flat.Dedup.Tests

def main : IO Unit := DFVS.Flat.Dedup.Tests.runTests
