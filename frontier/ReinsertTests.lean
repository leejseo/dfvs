import Reinsert

/-! Exercise the concrete loop in both modes on sparse inherited keys. -/
namespace DFVS.Flat.Reinsert.Tests
open Cslib.WordRAM

private def graph : Indexed.Data (Fin 3) :=
  ⟨[2,0,1],[(0,0),(1,2),(2,1),(1,0)]⟩

private def key : Fin 3 → ℕ := ![11,0,7]

private def flag (x : ℕ) (v : Fin 3) : Bool := x.testBit v.val

private def memory (h i x : ℕ) (a : ℕ) : ℕ :=
  let words := Induce.pack key graph
  if i ≤ a ∧ a < i+words.length then words[a-i]!
  else match graph.vs.find? (fun v => key v+h == a) with
    | some v => (flag x v).toNat
    | none => 2+((13*a+7)%62)

private def check (entry : Bank) (ticks result pc : ℕ) : IO (State 13) := do
  let s : State 13 := ⟨0,entry.data⟩
  unless run 6 program ticks s == some (result,ticks) &&
      (run 6 program (ticks-1) s).isNone do
    throw (IO.userError s!"Expected {result} after {ticks} instructions")
  let mut q := s
  for _ in [:ticks-1] do
    match step 6 program q with
    | .next t => q := t
    | .fault => throw (IO.userError s!"Fault at pc {q.pc}")
    | .halt _ => throw (IO.userError s!"Early halt at pc {q.pc}")
  unless q.pc == pc && q.data.regs 2 == entry.e && q.data.regs 3 == entry.e do
    throw (IO.userError s!"Wrong exit or scan cursor at pc {q.pc}")
  return q

private def checkList (h i p x : ℕ) : IO Unit := do
  let mem := memory h i x
  let keys := (graph.list (flag x)).val.map key
  let ticks := 8*graph.vs.length+3*keys.length+3
  let q ← check (listEntry mem graph i h p) ticks (p+keys.length) 23
  unless q.data.regs 5 == p+keys.length && ticks ≤ 6*(graph.list (flag x)).time do
    throw (IO.userError "Wrong list cursor or cost")
  for a in [:64] do
    let out := if p ≤ a && a < p+keys.length then keys[a-p]! else mem a
    unless q.data.mem a == out do
      throw (IO.userError s!"List scan with mask {x} changed word {a} to {q.data.mem a}")

private def checkInsertion (h g i x j : ℕ) (v : Fin 3) : IO Unit := do
  let mem := memory h i x
  let mask := Indexed.cup (Indexed.single v) (flag x)
  let n := (graph.card mask).val
  let ticks := 12*graph.vs.length+2*n+4
  let ok := decide (n ≤ j)
  let q ← check (insertEntry mem graph i h g j (key v)) ticks ok.toNat (if ok then 21 else 22)
  unless q.data.regs 8 == n && q.data.regs 5 == g do
    throw (IO.userError "Wrong marked count or bank")
  for a in [:64] do
    let out := match graph.vs.find? (fun u => key u+g == a) with
      | some u => (mask u).toNat
      | none => mem a
    unless q.data.mem a == out do
      throw (IO.userError s!"Insertion into mask {x} at pivot {v} gave wrong word {a}")
  -- Compare the actual indexed suffix with the unsplit indexed computation.
  let f : Indexed.Data (Fin 3) → Indexed.Mask (Fin 3) → ℕ →
      Indexed.Code (Option (Indexed.Mask (Fin 3))) := fun _ _ _ => pure none
  let old := graph.restoreOne f j v (flag x)
  let tail := resume f graph (stored q.data.mem key g) j (q.data.regs (if q.pc == 21 then 1 else 0))
  let view := fun (Y : Indexed.Mask (Fin 3)) => graph.vs.filter Y
  unless old.val.map view == tail.val.map view &&
      old.time == 4*graph.vs.length+4+tail.time do
    throw (IO.userError "Incorrect indexed restoration suffix or cost")

def runTests : IO Unit := do
  let empty : Indexed.Data (Fin 0) := ⟨[],[]⟩
  let _ ← check (listEntry (fun _ => 63) empty 63 0 63) 3 63 23
  for (h,g) in [(2,14),(14,2)] do
    for x in [:8] do
      checkList h 31 60 x
      for v in graph.vs do
        for j in [:4] do checkInsertion h g 31 x j v
  IO.println "Word-RAM restoration passed 17 list scans and 192 insertion tests."

end DFVS.Flat.Reinsert.Tests

def main : IO Unit := DFVS.Flat.Reinsert.Tests.runTests
