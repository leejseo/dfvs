import Scatter

/-!
Execute the sparse transfer on the six orders of the three blocks.
The banks have thirteen positions, of which only three are live.
-/
namespace DFVS.Flat.Scatter.Tests
open Cslib.WordRAM

private def finalState : ℕ → State 8 → State 8
  | 0, z => z
  | fuel+1, z =>
    match step 6 program z with
    | .next y => finalState fuel y
    | _ => z

private def graph : Indexed.Data (Fin 3) := ⟨[0,1,2],[]⟩

private def initial (i s t bits : ℕ) : State 8 :=
  let M := fun z : ℕ =>
    if i ≤ z && z < i+6 then [12,12,1,1,9,9].getD (z-i) 0
    else if z == s+12 then (bits.testBit 0).toNat
    else if z == s+1 then (bits.testBit 1).toNat
    else if z == s+9 then (bits.testBit 2).toNat
    else if t ≤ z && z < t+13 then 23
    else 27
  entry M graph i s t

private def check (i s t bits : ℕ) : IO Unit := do
  let x := initial i s t bits
  let y := finalState 52 x
  unless run 6 program 52 x == some (1,29) && (run 6 program 28 x).isNone do
    throw (IO.userError s!"Unexpected halt time for i={i}, s={s}, t={t}, mask={bits}")
  for z in [:64] do
    let expected :=
      if z == t+12 then (bits.testBit 0).toNat
      else if z == t+1 then (bits.testBit 1).toNat
      else if z == t+9 then (bits.testBit 2).toNat
      else x.data.mem z
    unless y.data.mem z == expected do
      throw (IO.userError s!"Incorrect cell {z} for i={i}, s={s}, t={t}, mask={bits}")

def runTests : IO Unit := do
  for bits in [:8] do
    for (i,s,t) in [(0,6,19),(0,19,6),(13,0,19),(13,19,0),(26,0,13),(26,13,0)] do
      check i s t bits
  let empty : Indexed.Data (Fin 0) := ⟨[],[]⟩
  let x := entry (fun _ => 27) empty 0 0 0
  unless run 6 program 4 x == some (1,2) && (List.range 64).all
      (fun z => (finalState 4 x).data.mem z == 27) do
    throw (IO.userError "The empty copy should halt in two steps without writing")
  -- All input words fit five bits. The first destination address is 32.
  let y := initial 0 6 20 7
  unless (run 5 program 52 y).isNone && run 6 program 52 y == some (1,29) do
    throw (IO.userError "Unexpected destination address overflow behavior")
  IO.println "Scatter passed all 48 sparse mask and block orders, the empty copy, and a width boundary."

end DFVS.Flat.Scatter.Tests

def main : IO Unit := DFVS.Flat.Scatter.Tests.runTests
