import Control
import Induce

/-!
Exercise the two fixed instruction lists with the CSLib interpreter.
The control script supplies only the split and join replies. All frame
accesses, branches, register transfers and jumps execute on the RAM.
-/
namespace ControlTests
open Cslib.WordRAM DFVS.Flat

private def advance (p : Program .standard 12) (w ticks : ℕ) (s : State 12) :
    IO (State 12) := do
  let mut q := s
  for _ in [:ticks] do
    match step w p q with
    | .next q' => q := q'
    | .fault => throw (IO.userError s!"Fault at pc {q.pc} with width {w}")
    | .halt v => throw (IO.userError s!"Early halt at pc {q.pc}, value {v}")
  return q

private def atPC (s : State 12) (pc : ℕ) (regs : List (Fin 12 × ℕ)) : IO Unit := do
  unless s.pc == pc do throw (IO.userError s!"Expected pc {pc}, got {s.pc}")
  for (i,v) in regs do
    unless s.data.regs i == v do
      throw (IO.userError s!"pc {pc}, register {i}: expected {v}, got {s.data.regs i}")

private def w := Control.width 4 3
private def old (i : ℕ) := (i+17) % 32

private def initial (fuel empty : ℕ) : State 12 :=
  let bank : Control.Bank := ⟨old,0,3,fuel,empty,0,0,0,0,0,0⟩
  ⟨0,bank.data⟩

private def frames (s : State 12) (expected : List ℕ) : IO Unit := do
  unless s.data.regs 2 == expected.length do throw (IO.userError "Wrong stack pointer")
  for (x,i) in expected.zipIdx do
    unless s.data.mem i == x do
      throw (IO.userError s!"Stack word {i}: expected {x}, got {s.data.mem i}")
  for i in [12:2^w] do
    unless s.data.mem i == old i do throw (IO.userError s!"Clobbered cell {i} above both frames")

private def fork (s : State 12) (k f child a b : ℕ) : IO (State 12) := do
  let q ← advance Control.program w 2 s
  atPC q 2 [(3,k),(4,f),(5,0)]
  let reply := (((q.data.set 7 1).set 8 a).set 9 b).set 11 child
  let t ← advance Control.program w 19 {q with data := reply}
  atPC t 0 [(3,child),(4,f-1),(5,a)]
  return t

private def sibling (s : State 12) (k f empty : ℕ) : IO (State 12) := do
  let t ← advance Control.program w 16 s
  atPC t 0 [(3,k),(4,f),(5,empty)]
  return t

private def join (s : State 12) (base k left right reply : ℕ) : IO (State 12) := do
  let q ← advance Control.program w 11 s
  atPC q 45 [(2,base),(3,k),(8,left),(6,right),(11,base)]
  let t ← advance Control.program w 1 {q with data := q.data.set 6 reply}
  atPC t 25 [(6,reply)]
  return t

private def control : IO Unit := do
  -- Fuel exhaustion precedes the empty test. The default split reply fails.
  for (s,v,t) in [(initial 0 1,0,5),(initial 1 1,1,6),(initial 1 0,0,8)] do
    unless run w Control.program t s == some (v,t) &&
        (run w Control.program (t-1) s).isNone do
      throw (IO.userError s!"Unexpected control return at {t} instructions")
  -- Two nested forks, then a third fork reusing the second frame.
  let a ← fork (initial 4 0) 3 4 2 0 0
  let root := [3,3,2,0,0,0]
  frames a root
  let b ← fork a 2 3 1 1 0
  frames b (root ++ [2,2,1,0,0,6])
  let c ← advance Control.program w 4 b
  atPC c 25 [(6,1)]
  let d ← sibling c 1 2 0
  frames d (root ++ [2,2,1,1,1,6])
  let e ← advance Control.program w 2 d
  atPC e 2 [(2,12),(3,1),(4,2)]
  let fail ← advance Control.program w 4 {e with data := e.data.set 7 0}
  atPC fail 25 [(6,0)]
  let left ← join fail 6 2 1 0 0
  frames left root
  -- The failed left subtask must still be followed by the right subtask.
  let r ← sibling left 2 3 0
  let saved := [3,3,2,0,1,0]
  frames r saved
  let f ← fork r 2 3 2 1 1
  frames f (saved ++ [2,2,2,1,0,6])
  let g ← advance Control.program w 4 f
  let h ← sibling g 2 2 1
  frames h (saved ++ [2,2,2,1,1,6])
  let i ← advance Control.program w 4 h
  let right ← join i 6 2 1 1 1
  frames right saved
  let final ← join right 0 3 0 1 0
  frames final []
  unless run w Control.program 2 final == some (0,2) do
    throw (IO.userError "Root did not halt after popping both frames")

private def child {n : ℕ} (d : DFVS.Indexed.Data (Fin n)) (key : Fin n → ℕ)
    (i j h width : ℕ) (mem : ℕ → ℕ) (marked : Fin n → Bool) :
    IO ((ℕ → ℕ) × ℕ) := do
  let input : State 12 := ⟨0,(Induce.entry mem d i j h).data⟩
  -- Independent stable filtering of the vertices and arc occurrences.
  let vs := (d.vs.filter marked).flatMap fun u => [key u,key u]
  let es := (d.es.filter fun (u,v) => marked u && marked v).flatMap fun (u,v) => [key u,key v]
  let out := vs ++ es
  let cost := fun u v => if !marked u then 8 else if !marked v then 11 else 16
  let ticks := 9 + (d.vs.map fun u => cost u u).sum + (d.es.map fun (u,v) => cost u v).sum
  let q ← advance Induce.program width (ticks-1) input
  let stop := i+2*(d.vs.length+d.es.length)
  let last := j+out.length
  atPC q 21 [(2,stop),(3,stop),(4,stop),(5,last),(6,1),(7,j+vs.length),(11,h)]
  unless run width Induce.program ticks input == some (last,ticks) do
    throw (IO.userError s!"Incorrect restriction halt at {ticks}, cursor {last}")
  -- Check the entire address range, including the frame directly after output.
  for z in [:2^width] do
    let expect := if j ≤ z && z < last then out[z-j]! else mem z
    unless q.data.mem z == expect do
      throw (IO.userError s!"Child output at {z}: expected {expect}, got {q.data.mem z}")
  return (q.data.mem,q.data.regs 5)

private def children {n : ℕ} (d : DFVS.Indexed.Data (Fin n)) (key : Fin n → ℕ)
    (a b : ℕ) : IO Unit := do
  let cap := 16
  let i := 2*cap
  let records := (d.vs.flatMap fun u => [key u,key u]) ++
    (d.es.flatMap fun (u,v) => [key u,key v])
  let j := i+records.length
  let width := Induce.width cap records.length
  let mark := fun (mask : ℕ) (v : Fin n) => mask.testBit v.val
  let mem := fun z =>
    if z < i then
      (d.vs.any fun v => key v == z % cap && mark (if z < cap then a else b) v).toNat
    else if z < j then records[z-i]! else 37
  let (next,cursor) ← child d key i j 0 width mem (mark a)
  let _ ← child d key i cursor cap width next (mark b)

private def induce : IO Unit := do
  children (n := 0) ⟨[],[]⟩ Fin.elim0 0 0
  let d : DFVS.Indexed.Data (Fin 3) :=
    ⟨[2,0,1],[(0,1),(1,1),(2,0),(0,1),(2,2),(1,2),(2,0)]⟩
  for a in [:8] do
    for b in [:8] do
      children d ![13,0,8] a b

end ControlTests

def main : IO Unit := do
  ControlTests.control
  ControlTests.induce
  IO.println "Word-RAM control passed three terminal cases, a nested fork script and 65 pairs of child restrictions."
