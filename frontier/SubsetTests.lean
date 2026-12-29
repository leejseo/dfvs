import SubsetLoop

/-!
Observe the mask each time execution reaches PC 0, before advancing the
carry. The reference list is the indexed specification of intersection
guesses. Only the test materializes that list.
-/
namespace DFVS.Flat.SubsetLoop.Tests
open Cslib.WordRAM

private def memory (w i seed : ℕ) (keys : List ℕ) : Induce.Mem := fun a =>
  if keys.contains a then 0
  else if i ≤ a && a < i+keys.length then keys.getD (a-i) 0
  else if seed == 0 then 2^w-1
  else 2+(5*a+seed)%(2^w-2)

private structure Counts where
  cases : ℕ := 0
  masks : ℕ := 0
  steps : ℕ := 0

private def check (total : Counts) (w i seed : ℕ) (keys : List ℕ) : IO Counts := do
  let e := i+keys.length
  unless e < 2^w && keys.all (· < i) && keys.eraseDups == keys do
    throw (IO.userError s!"Bad test layout for {keys} at {i}")
  let m := memory w i seed keys
  let start := atPC 0 m i e i 0 0
  let ticks := 15*2^keys.length-12
  let mut z := start
  let mut seen := 0
  let mut expected := Indexed.Data.order keys Indexed.zero
  for tick in [:ticks-1] do
    if z.pc == 0 then
      let x::xs := expected | throw (IO.userError s!"Extra mask at tick {tick} for {keys}")
      -- Check every address, including holes, the input list and the
      -- otherwise unused guard words on both sides of the list.
      for a in [:2^w] do
        let want := if keys.contains a then (x a).toNat else m a
        unless z.data.mem a == want do
          throw (IO.userError s!"Keys {keys}, mask {seen}, address {a}, expected {want}, got {z.data.mem a}")
      expected := xs
      seen := seen+1
    match step w program z with
    | .next y => z := y
    | .halt _ => throw (IO.userError s!"Early halt at tick {tick} for {keys}")
    | .fault => throw (IO.userError s!"Fault at PC {z.pc} for {keys}")
  unless expected.isEmpty && seen == 2^keys.length do
    throw (IO.userError s!"Presented {seen} masks for {keys}")
  unless z.pc == 10 && z.data.regs 4 == i do
    throw (IO.userError s!"Wrong terminal cursor for {keys}")
  match step w program z with
  | .halt 1 => pure ()
  | _ => throw (IO.userError s!"Missing final halt for {keys}")
  for a in [:2^w] do
    unless z.data.mem a == m a do
      throw (IO.userError s!"Keys {keys} did not restore address {a}")
  unless run w program ticks start == some (1,ticks) &&
      (run w program (ticks-1) start).isNone do
    throw (IO.userError s!"Wrong interpreter count for {keys}, expected {ticks}")
  return ⟨total.cases+1,total.masks+seen,total.steps+ticks⟩

def runTests : IO Unit := do
  let mut stats : Counts := {}
  -- Every ordered subset of four dense or sparse keys, both at the
  -- first available address and separated by a dirty gap.
  for (pool,base) in [([0,1,2,3],4),([0,2,5,7],8)] do
    for bits in [:16] do
      let selected := pool.zipIdx.filterMap fun (key,j) =>
        if bits.testBit j then some key else none
      for keys in selected.permutations do
        stats ← check stats 4 base 0 keys
        stats ← check stats 4 (base+3) 7 keys
  -- Longer carry chains in both directions. The sparse list ends at
  -- the largest five-bit cursor. The last example has no live keys.
  let dense := List.range 7
  let sparse := [23,17,2,10,0,1,9]
  stats ← check stats 4 7 1 dense
  stats ← check stats 4 7 2 dense.reverse
  stats ← check stats 5 24 3 sparse
  stats ← check stats 5 24 4 sparse.reverse
  stats ← check stats 1 1 0 []
  unless stats.cases == 265 && stats.masks == 3045 && stats.steps == 42495 do
    throw (IO.userError "Subset regression coverage changed")
  IO.println s!"Subset loop passed {stats.cases} inputs, {stats.masks} ordered masks and {stats.steps} instructions, with all memory restored."

end DFVS.Flat.SubsetLoop.Tests

def main : IO Unit := DFVS.Flat.SubsetLoop.Tests.runTests
