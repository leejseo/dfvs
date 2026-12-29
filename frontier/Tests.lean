import Frontier
import Stack

/-! Exercise the CSLib interpreter on both outcomes and all loop branches. -/
namespace FlatTests
open DFVS

def expect {n : Nat} (es : List (Fin n × Fin n)) (k : Nat) (z : Vector Nat n)
    (v t : Nat) : IO Unit := do
  let r := Flat.check es k z
  unless r == some (v,t) do
    throw (IO.userError s!"Expected ({v}, {t}), got {r}")

def graph (g : Nat) : List (Fin 2 × Fin 2) :=
  [(0,0),(0,1),(1,0),(1,1)].zipIdx.filterMap fun (e,i) =>
    if g.testBit i then some e else none

def allPairs : IO Unit := do
  for g in [:16] do
    let es := graph g
    for k in [0,1,2,1000] do
      for a in [:7] do
        for b in [:7] do
          let z := #v[a,b]
          let ok := (z.toList.filter (· == 0)).length ≤ k &&
            es.all fun (u,v) => z.get u == 0 || z.get v == 0 || z.get u > z.get v
          let some (v,t) := Flat.check es k z | throw (IO.userError "Fault or fuel exhaustion")
          unless v == (if ok then 1 else 0) && t ≤ Flat.cost 2 es.length do
            throw (IO.userError s!"Mismatch g={g} k={k} z={z.toList}")
      if let some z := (Indexed.Packed.capped 2 es k).1 then
        let some (1,_) := Flat.check es k z | throw (IO.userError "Solver certificate rejected")

open Cslib.WordRAM DFVS.Flat.Stack in
def stackTest : IO Unit := do
  let code : Program .standard 3 :=
    setupInput ++ [.op (.const 2 12)] ++ push ++ [.op (.const 2 2)] ++ push ++
      pop ++ pop ++ [.halt 2]
  unless run 4 code 14 (.init [3,1,4]) == some (12,14) do
    throw (IO.userError "Expected the first label after two pops")
  let full : Program .standard 3 := setupInput ++ push ++ [.halt 1]
  unless run 2 full 6 (.init [1,2]) == none && run 3 full 6 (.init [1,2]) == some (1,6) do
    throw (IO.userError "Stack pointer boundary mismatch")

end FlatTests

open FlatTests in
def main : IO Unit := do
  expect [] 5 #v[] 1 8
  expect [(0,0)] 0 #v[0] 0 11
  expect [(0,0)] 1 #v[1] 0 21
  expect [(0,0),(0,0)] 1 #v[0] 1 31
  expect [(0,1),(1,0),(1,2)] 1 #v[2,0,1] 1 48
  stackTest
  allPairs
  IO.println "Word-RAM interpreter passed 3136 two-vertex inputs, solver certificates, five exact verifier counts and stack tests."
