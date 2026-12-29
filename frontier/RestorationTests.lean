import Restoration
import Merge
import SubsetLoop

/-!
Drive the word programs with the output memory of the preceding call.
At each unsolved visit by SubsetLoop, run GuessGuard and read its
return flag, count and residual bank for the indexed continuation. Compare each compression and the final answer to
the indexed solver. The test driver supplies the call registers.
-/
namespace DFVS.Flat.Restoration.Tests
open Cslib.WordRAM
open Induce (Mem)
open Indexed (oracleFree)

private abbrev V := Fin 3
private abbrev Graph := Indexed.Data V
private abbrev Mask := Indexed.Mask V
private abbrev Answer := Option Mask

private def q := 8
private def w := Slots.width q
private def key : V → ℕ := ![7,0,4]
private def verts : List V := [2,0,1]
private def decode (z : ℕ) := verts.find? fun x => key x == z
private def freeze (x : Mask) : Mask := ![x 0,x 1,x 2]
private def view (x : Mask) := verts.filter x
private def showAns (x : Answer) := x.map view

private structure Counts where
  graphs : ℕ := 0
  saved : ℕ := 0
  retries : ℕ := 0
  inserted : ℕ := 0
  compressions : ℕ := 0
  masks : ℕ := 0
  guards : ℕ := 0
  successes : ℕ := 0
  ticks : ℕ := 0

private abbrev Log := IO.Ref Counts

/-- Compare the run interpreter with the sequence of individual steps.
The hook lets a caller inspect the live subset at the loop head. -/
private def call {r : ℕ} (s : Log) (name : String) (p : Program .standard r)
    (start : State r) (fuel want : ℕ) (exactTime : Bool := true)
    (hook : Mem → IO Mem := fun m => pure m) : IO Mem := do
  let some (value,ticks) := run w p fuel start |
    throw (IO.userError s!"{name} failed with fuel {fuel}")
  unless value == want && (!exactTime || ticks == fuel) &&
      (run w p (ticks-1) start).isNone do
    throw (IO.userError s!"{name} returned {value} after {ticks} instructions, expected {want} within {fuel}")
  let mut z := start
  for _ in [:ticks-1] do
    if z.pc == 0 then
      let M ← hook z.data.mem
      z := {z with data := {z.data with mem := M}}
    match step w p z with
    | .next y => z := y
    | .fault => throw (IO.userError s!"{name} fault at {z.pc}")
    | .halt _ => throw (IO.userError s!"{name} halted early at {z.pc}")
  match step w p z with
  | .halt v =>
    unless v == want do throw (IO.userError s!"{name} step/run mismatch")
  | _ => throw (IO.userError s!"{name} failed to halt at {z.pc}")
  s.modify fun t => {t with ticks := t.ticks+ticks}
  return z.data.mem

private def block (M : Mem) (i : ℕ) (xs : List ℕ) : IO Unit := do
  for x in xs, j in [:xs.length] do
    unless M (i+j) == x do
      throw (IO.userError s!"Address {i+j} holds {M (i+j)}, expected {x}")

private def bankAt (M : Mem) (h : ℕ) (x : Mask) : IO Unit := do
  for v in verts do
    unless M (h+key v) == (x v).toNat do
      throw (IO.userError s!"Wrong mask at base {h}, vertex {v}")

-- Two successful child replies and a separator contribute the three
-- vertices in different banks. Unused keys and workspace start dirty.
private def dirt (a : ℕ) := 2+(97*a+7)%1021

private def initial (d : Graph) (W : Mask) : Mem :=
  let records := Induce.pack key d
  fun a =>
    if 8*q ≤ a then records.getD (a-8*q) (dirt a)
    else match decode (a%q) with
    | none => dirt a
    | some v =>
      match a/q with
      | 0 => (v == 0 || (v == 2 && !(W v))).toNat
      | 1 => (v == 1).toNat
      | 2 => (v == 2 && W v).toNat
      | 3 => if v == 0 then (W v).toNat else if v == 2 && !W v then 0 else dirt a
      | 4 => if v == 1 then (W v).toNat else dirt a
      | _ => dirt a

private def listKeys (s : Log) (M : Mem) (d : Graph) (x : Mask) (h p : ℕ) : IO Mem := do
  let xs := (view x).map key
  let T ← call s "extract" Reinsert.program ⟨0,(Reinsert.listEntry M d (8*q) h p).data⟩
    (8*verts.length+3*xs.length+3) (p+xs.length)
  block T p xs
  bankAt T h x
  return T

private def frame (M : Mem) (i : ℕ) (d : Graph) : IO Graph := do
  let b := base q + i*Isolate.stride q
  let e := M b
  unless e == b+1+2*d.es.length do
    throw (IO.userError s!"Wrong end pointer {e} at archive slot {i}")
  let mut es := []
  for j in [:(e-b-1)/2] do
    let some u := decode (M (b+1+2*j)) | throw (IO.userError "Unknown tail key")
    let some v := decode (M (b+2+2*j)) | throw (IO.userError "Unknown head key")
    es := (u,v)::es
  unless es.reverse == d.es do throw (IO.userError s!"Wrong arc list in slot {i}")
  return ⟨verts,es.reverse⟩

private def isolate (d : Graph) (x : V) : Graph :=
  ⟨verts,d.es.filter fun (u,v) => u != x && v != x⟩

private def descend (s : Log) (M : Mem) (d : Graph) (L : List V) : IO Mem := do
  let b := base q
  let C := Isolate.stride q
  let m := d.es.length
  let mut T := M
  if !L.isEmpty then
    T ← call s "seed copy" Copy.program
      ⟨0,(Copy.entry T (8*q+2*verts.length) (b+1) (2*m)).data⟩ (12*m+2) (b+1+2*m)
    T ← call s "stamp header" header ⟨0,headData T b (b+1+2*m)⟩ 2 (b+1+2*m)
    s.modify fun t => {t with saved := t.saved+1}
  let mut ticks := 2
  let mut g := d
  for x in L do
    ticks := ticks+10
    for (u,v) in g.es do ticks := ticks + (if u == x then 6 else if v == x then 7 else 12)
    g := isolate g x
  T ← call s "isolate" Isolate.program ⟨0,(Isolate.entry T (10*q) L.length b C).data⟩
    ticks (b+L.length*C)
  if !L.isEmpty then
    let _ ← frame T L.length g
  else
    unless T b == dirt b do throw (IO.userError "Empty descent wrote a slot")
  return T

private def verifyFrames (M : Mem) (d : Graph) (L : List V) : IO Unit := do
  block M (8*q) (Induce.pack key d)
  block M (10*q) (L.map key)
  bankAt M 0 Indexed.zero
  let mut g := d
  for x in L, i in [:L.length] do
    let _ ← frame M i g
    g := isolate g x
  if !L.isEmpty then
    let _ ← frame M L.length g
    pure ()

-- Preserve the counter registers while the guard writes the residual bank.
-- Replay the indexed specification independently for comparison.
private def compress (s : Log) (M : Mem) (d : Graph) (h j : ℕ) : IO (Mem × Answer) := do
  let W := freeze (Reinsert.stored M key h)
  let r := (view W).length
  let A ← listKeys s M d W h (4*q)
  bankAt A 0 Indexed.zero
  let remaining ← IO.mkRef (d.seq W)
  let acc ← IO.mkRef (none : Answer)
  let probe (P : Mem) : IO Mem := do
    let x::xs ← remaining.get | throw (IO.userError "Subset loop overran the list")
    bankAt P 0 x
    let guess := freeze (Reinsert.stored P key 0)
    remaining.set xs
    s.modify fun t => {t with masks := t.masks+1}
    if (← acc.get).isSome then return P
    let start : State 15 := ⟨0,(GuessGuard.entry P d q h j).data⟩
    let some (flag,ticks) := run w GuessGuard.program (GuessGuard.ram d) start |
      throw (IO.userError "Guard did not halt")
    let mut z := start
    for _ in [:ticks-1] do
      let .next y := step w GuessGuard.program z |
        throw (IO.userError "Guard ended before its recorded halt")
      z := y
    let N := z.data.mem
    let count := z.data.regs 8
    bankAt N (5*q) (Indexed.diff W guess)
    unless count == (view guess).length && flag == GuessGuard.status d W j guess do
      throw (IO.userError "Incorrect guard count or flag")
    let R := freeze (GuessGuard.stored N q key)
    acc.set (GuessGuard.resume d guess R j count flag).val
    s.modify fun t => {t with ticks := t.ticks+ticks, guards := t.guards+1}
    return N
  let B ← call s "subset loop" SubsetLoop.program (SubsetLoop.entry A (4*q) r)
    (15*2^r-12) 1 true probe
  unless (← remaining.get).isEmpty do throw (IO.userError "Subset loop missed a guess")
  bankAt B 0 Indexed.zero
  block B (4*q) ((view W).map key)
  bankAt B h W
  let answer := (← acc.get).map freeze
  unless showAns answer == showAns (d.compressKnown oracleFree W j).val do
    throw (IO.userError "Compression differs from indexed subset traversal")
  s.modify fun t => {t with compressions := t.compressions+1}
  match answer with
  | none => return (B,none)
  | some Y => return (Slots.put B h q key d Y,some Y)

private def attempt (s : Log) (M : Mem) (d : Graph) (L : List V) (j : ℕ) :
    IO (Mem × ℕ × Answer) := do
  let mut T := M
  let mut h := 0
  let mut answer : Answer := some Indexed.zero
  for i in (List.range L.length).reverse do
    let some X := answer | break
    let some v := decode (T (10*q+i)) | throw (IO.userError "Unknown pivot key")
    unless v == L[i]! do throw (IO.userError "Wrong pivot in reverse scan")
    let g ← frame T i ((L.take i).foldl isolate d)
    bankAt T h X
    let out := if h == q then 2*q else q
    let enlarged := Indexed.cup (Indexed.single v) X
    let c := (view enlarged).length
    T ← call s "insert" Reinsert.program
      ⟨0,(Reinsert.insertEntry T g (8*q) h out j (T (10*q+i))).data⟩
      (12*verts.length+2*c+4) (decide (c ≤ j)).toNat
    s.modify fun t => {t with inserted := t.inserted+1}
    bankAt T out enlarged
    bankAt T h X
    h := out
    if c ≤ j then
      answer := some (freeze (Reinsert.stored T key h))
    else
      let (U,a) ← compress s T g h j
      T := U
      answer := a
    if let some x := answer then bankAt T h x
  verifyFrames T d L
  return (T,h,answer)

private def check (s : Log) (es : List (V × V)) (bits k opt : ℕ) : IO Unit := do
  let d : Graph := ⟨verts,es⟩
  let W : Mask := fun x => bits.testBit x.val
  let L := view W
  unless d.vol ≤ q && k ≤ q do throw (IO.userError "Test case exceeds the chosen capacity")
  let M := initial d W
  let merged ← call s "merge" Merge.program
    ⟨0,(Merge.entry M d q (8*q) true true).data⟩ (24*verts.length+4) 1 false
  bankAt merged (7*q) W
  let clearedM ← call s "zero bank" clearProgram ⟨0,cleared merged q d⟩ (5*verts.length+2) 0
  let ready ← listKeys s clearedM d W (7*q) (10*q)
  let mut T ← descend s ready d L
  verifyFrames T d L
  let mut answer : Answer := none
  for j in [:k+1] do
    if j > 0 then s.modify fun t => {t with retries := t.retries+1}
    let (U,h,a) ← attempt s T d L j
    T := U
    answer := a
    if let some x := a then
      unless j == opt && (view x).length == opt do
        throw (IO.userError s!"First success at budget {j} with answer {view x}, expected optimum {opt}")
      T ← call s "scatter" Scatter.program (Scatter.entry T d (8*q) h (7*q))
        (9*verts.length+2) 1
      bankAt T (7*q) x
      s.modify fun t => {t with successes := t.successes+1}
      break
  unless answer.isSome == decide (opt ≤ k) && showAns answer == showAns (d.restore oracleFree W k).val do
    throw (IO.userError s!"Restoration mismatch on {es}, mask {bits}, budget {k}")
  if answer.isNone then bankAt T (7*q) W
  verifyFrames T d L
  -- Check every protected cell, not just the endpoints, on each case.
  for a in [14*q:42*(q*q)] do
    unless T a == dirt a do throw (IO.userError s!"Changed protected address {a}")
  s.modify fun t => {t with graphs := t.graphs+1}

def runTests : IO Unit := do
  let s ← IO.mkRef ({} : Counts)
  -- Each row supplies a graph, a known FVS as three bits, a budget and
  -- the optimum. The vertex list is [2,0,1], mapped to sparse keys [4,7,0].
  check s [(0,1),(1,2)] 0 2 0
  check s [] 7 0 0
  check s [(0,0)] 1 0 1
  check s [(0,0)] 1 2 1
  check s [(0,0),(1,1)] 3 2 2
  check s [(0,1),(1,2),(2,0)] 1 1 1
  check s [(0,1),(1,2),(2,0)] 7 2 1
  check s [(1,1),(2,0),(0,2)] 7 0 2
  let t ← s.get
  unless t.graphs == 8 && t.saved == 7 && t.retries == 5 && t.inserted == 20 &&
      t.compressions == 13 && t.masks == 30 && t.successes == 6 && t.guards == 22 && t.ticks == 4160 do
    throw (IO.userError "Restoration coverage or instruction count changed")
  IO.println s!"Restoration passed {t.graphs} merges and descents, {t.saved} archive copies, {t.retries} retries, {t.inserted} insertions, {t.compressions} compressions, {t.masks} guesses and {t.guards} guard runs."
  IO.println s!"{t.successes} final scatters, {t.graphs-t.successes} failures, {t.ticks} RAM instructions. Each case preserved all {42*(q*q)-14*q} protected words."

end DFVS.Flat.Restoration.Tests

def main : IO Unit := DFVS.Flat.Restoration.Tests.runTests
