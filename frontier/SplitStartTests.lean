import SplitStart

/-! Exact lengths and memory effects of both instruction runs, using the
actual indexed pivot reply. Live keys are sparse and nonmonotone. -/
namespace DFVS.Flat.SplitStart.Tests
open Cslib.WordRAM

private def advance (s : State 13) (n : ℕ) : IO (State 13) := do
  let mut z := s
  for _ in [:n] do
    match step 8 program z with
    | .next z' => z := z'
    | .halt v => throw (IO.userError s!"Premature split halt {v} at {z.pc}")
    | .fault => throw (IO.userError s!"Split fault at {z.pc}")
  return z

private def fields {n : ℕ} (d : Indexed.Data (Fin n)) (p : Indexed.Division (Fin n)) :=
  (p.budget, d.vs.map p.S, d.vs.map p.A, d.vs.map p.B)

private def check {n : ℕ} (d : Indexed.Data (Fin n)) (key : Fin n → ℕ)
    (k expected total : ℕ) : IO Unit := do
  let R := 8
  let mem := fun i => if i < 8*R then 42 else (Induce.pack key d).getD (i-8*R) 61
  let first := 5*d.vs.length+1
  let x ← advance ⟨0,(entry mem d R k).data⟩ first
  unless x.pc == 5 do throw (IO.userError "Missing pivot request")
  let live := d.vs.map key
  for i in [:256] do
    let v := if live.contains i then 0 else mem i
    unless x.data.mem i == v do throw (IO.userError s!"Bad zero pass at {i}")
  let pivot := (d.pivot Indexed.zero).val
  let u := (pivot.map key).getD 0
  let start : State 13 := ⟨5,(x.data.set 8 pivot.isSome.toNat).set 9 u⟩
  let left := total-first
  unless run 8 program left start == some (expected,left) &&
      (run 8 program (left-1) start).isNone do
    throw (IO.userError s!"Bad split status or time at budget {k}")
  let done ← advance start (left-1)
  for i in [:256] do
    let value :=
      if expected == 0 then x.data.mem i
      else if R ≤ i && i < 2*R && live.contains (i-R) then
        (pivot.isSome && i-R != u).toNat
      else if 2*R ≤ i && i < 3*R && live.contains (i-2*R) then
        (pivot.isSome && i-2*R == u).toNat
      else x.data.mem i
    unless done.data.mem i == value do throw (IO.userError s!"Bad split mask or frame at {i}")
  let p := d.split k
  unless (answer d k).map (fields d) == p.val.map (fields d) &&
      charge d k == total + residual d k && charge d k ≤ 7*p.time do
    throw (IO.userError "Disagreement with indexed split")

def tests : IO Unit := do
  let key := fun v : Fin 3 => [0,7,3].getD v.val 0
  let node := fun es => (⟨[2,0,1],es⟩ : Indexed.Data (Fin 3))
  check (n := 0) ⟨[],[]⟩ Fin.val 0 1 6
  check (node [(0,2),(1,2)]) key 0 1 45
  check (node [(1,1)]) key 0 0 19
  check (node [(1,1)]) key 2 3 51
  check (node [(0,0)]) key 1 2 51
  check (node [(0,2),(2,0)]) key 2 3 51
  IO.println "Split setup passed on six graphs with indexed pivot replies, sparse keys and exact times."

end DFVS.Flat.SplitStart.Tests

def main : IO Unit := DFVS.Flat.SplitStart.Tests.tests
