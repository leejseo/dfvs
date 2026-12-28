import DFVS.RamMain

/-! Executable checks against a direct enumeration of closed walks on
three vertices. Run with ./runlean --run MachineTests.lean. -/
open DFVS
namespace Three

def vertices : List (Fin 3) := [0,1,2]

def graph (z x : Nat) : RamCycle.Input 3 :=
  let row := fun u : Fin 3 => vertices.filter (fun v => z.testBit (3*u.val + v.val))
  ⟨fun i => (row i).length, fun i => (row i).get, fun i => x.testBit i.val⟩

/-- Every vertex on a positive closed walk lies on a cycle of length at most three. -/
def onCycle (z x : Nat) (u : Fin 3) : Bool :=
  let e := fun a b : Fin 3 =>
    !(x.testBit a.val) && !(x.testBit b.val) && z.testBit (3*a.val + b.val)
  e u u || vertices.any fun v => e u v && (e v u || vertices.any fun w => e v w && e w u)

def check (z x : Nat) : IO Unit := do
  let g := graph z x
  let r := RamCycle.run g
  let acyclic := !(vertices.any (onCycle z x))
  let good := match r.1 with
    | none => acyclic
    | some v => onCycle z x v
  let first := match (RamCycle.tick g)^[r.2-1] (.inr (RamCycle.blank 3)) with
    | .inl _ => false
    | .inr s => match RamCycle.step g s with
      | .inl ans => decide (ans = r.1)
      | .inr _ => false
  if !good || !first || r.2 > 10 + g.arcs then
    throw (IO.userError s!"Cycle test failed at graph {z}, mask {x}, result {repr r}")

  let stale : RamCycle.State 3 :=
    ⟨3, some 2, fun _ => some 0, fun _ => true, fun _ => true, fun _ => 3⟩
  if x = 0 then
    for k in [:2] do
      let (d,j) := Ram.entry g g.arcs k
      let step := Ram.entryStep g k
      let ok := match step^[j-1] (.cold stale), step^[j] (.cold stale) with
        | .reply _, .done a => a == d && match a with
          | .emptySet => acyclic
          | .infeasible => !acyclic && k == 0
          | .cycle v => k == 1 && onCycle z 0 v
        | _, _ => false
      if !ok || j > 15 + g.arcs then
        throw (IO.userError s!"Entry test failed at graph {z}, budget {k}")
  -- Reject an unfinished proposal, try x, then offer the entire vertex set.
  let all : RamCheck.Bits 3 := fun _ => true
  let zero : RamCheck.Bits 3 := fun _ => false
  let ps : List (RamStream.Packet 3) := [(all,all),(g.deleted,zero),(all,zero)]
  let t := RamStream.machine g 3 zero ps stale
  let expected := if acyclic then g.deleted else all
  let read := fun f : RamCheck.Bits 3 => vertices.map f
  -- Each all-deleted DFS skips three roots then halts in the fourth transition.
  let time := 30 + (26 + r.2) + (if acyclic then 0 else 30)
  if t.1.map read != some (read expected) || t.2 != time then
    throw (IO.userError s!"Verifier failed at graph {z}, mask {x}, time {t.2}, expected {time}")

end Three

def main : IO Unit := do
  for z in [:512] do
    for x in [:8] do
      Three.check z x
  IO.println "Entry, cycle and stream tests passed for all 512 graphs and 8 deletion masks on three vertices"
