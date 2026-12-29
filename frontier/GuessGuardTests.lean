import GuessGuard

/-! Sparse, shuffled vertex records and dirty unused addresses. -/
namespace DFVS.Flat.GuessGuard.Tests
open Cslib.WordRAM

private def graph : Indexed.Data (Fin 3) :=
  ⟨[2,0,1],[(0,0),(1,2),(2,1),(1,0)]⟩

private def key : Fin 3 → ℕ := ![7,0,5]

private def bits (i : ℕ) : Indexed.Mask (Fin 3) := fun v => i.testBit v.val

private def memory (q g i w a : ℕ) : ℕ :=
  let records := Induce.pack key graph
  if 8*q ≤ a && a < 8*q+records.length then records[a-8*q]!
  else match graph.vs.find? (fun v => key v == a || key v+g == a) with
    | some v => (bits (if a < q then i else w) v).toNat
    | none => 2+((17*a+11*i+7*w+3*g)%120)

private def check (g i w j : ℕ) : IO Unit := do
  let q := graph.vol
  let M := memory q g i w
  let s : State 15 := ⟨0,(entry M graph q g j).data⟩
  let width := Slots.width q
  let count := (graph.vs.filter (bits i)).length
  let rest := (graph.vs.filter (fun v => bits w v && !bits i v)).length
  let bad := (graph.vs.filter (fun v => bits i v && !bits w v)).length
  let ans := if bad > 0 || j < count then 0 else if rest == 0 then 1 else 2
  let t := 14*graph.vs.length+(if bad > 0 then 3 else if j < count then 4 else 5)
  unless run width program (ram graph) s == some (ans,t) &&
      (run width program (t-1) s).isNone do
    throw (IO.userError s!"Unexpected result or duration for g={g}, I={i}, W={w}, j={j}")
  let mut z := s
  for _ in [:t-1] do
    match step width program z with
    | .next y => z := y
    | _ => throw (IO.userError s!"Unexpected stop at {z.pc}")
  unless z.pc == 19-ans && z.data.regs 8 == count && z.data.regs 9 == rest &&
      z.data.regs 10 == bad && z.data.regs 3 == 8*q+2*graph.vs.length do
    throw (IO.userError "Wrong exit or counts")
  for a in [:12*q] do
    let expect := match graph.vs.find? (fun v => key v+5*q == a) with
      | some v => (bits w v && !bits i v).toNat
      | none => M a
    unless z.data.mem a == expect do
      throw (IO.userError s!"Wrong cell {a} for g={g}, I={i}, W={w}, j={j}")
  -- Run the disjoint solver only with a singleton remainder and budget at most one.
  if ans == 2 && (rest > 1 || j-count > 1) then return
  -- Compare the actual indexed continuation with the original computation.
  let old := graph.tryGuess Indexed.oracleFree (bits w) j (bits i)
  let tail := resume graph (bits i) (stored z.data.mem q key) j (z.data.regs 8) ans
  let view := fun (Y : Indexed.Mask (Fin 3)) => graph.vs.filter Y
  let front := if ans == 0 then 4*graph.vs.length+4 else 8*graph.vs.length+8
  unless old.val.map view == tail.val.map view && old.time == front+tail.time &&
      ram graph+tail.time ≤ 4*old.time do
    throw (IO.userError s!"Indexed disagreement for g={g}, I={i}, W={w}, j={j}")

def runTests : IO Unit := do
  let empty : Indexed.Data (Fin 0) := ⟨[],[]⟩
  let s := entry (fun _ => 255) empty 1 1 0
  unless run (Slots.width 1) program 5 ⟨0,s.data⟩ == some (1,5) do
    throw (IO.userError "Empty graph guard failed")
  for g in [8,11,16] do
    for i in [:8] do
      for w in [:8] do
        for j in [:4] do check g i w j
  IO.println "Word-RAM guess guard passed 769 runs and 657 indexed comparisons."

end DFVS.Flat.GuessGuard.Tests

def main : IO Unit := DFVS.Flat.GuessGuard.Tests.runTests
