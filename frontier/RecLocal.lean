import RecCallback

/-! # Isolation of the low-memory address operands -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Segment)

def hole : Segment 48 := ⟨1,fun _ => [.halt 0],fun _ => rfl⟩
def inner := (controller hole).close 41

theorem hole_good : hole.Good := by
  intro pc
  simp [hole,Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]

theorem inner_fixed : Link.Fixed inner := Segment.close_fixed (controller_good hole_good) _

def guard (i : ℕ) : Bool :=
  if i ≤ 992 then 988 < i
  else if i ≤ 1031 then 1029 < i
  else if i ≤ 6168 then 6164 < i
  else if i ≤ 6207 then 6205 < i
  else if i ≤ 8077 then 8050 < i
  else if i ≤ 8283 then 8256 < i
  else false

def small (i : ℕ) (r : Fin 48) : Bool :=
  r.val != 33 && (r.val != 25 || guard i)

def ok (i : ℕ) (o : Instr .standard 48) : Bool :=
  let fall := !guard (i+1) || guard i
  match o with
  | .op (.const d _) | .op (.alu _ d _) => d.val == 25 || fall
  | .op (.load d a) => small i a && (d.val == 25 || fall)
  | .op (.store a b) => small i a && small i b && fall
  | .op (.copy d a) => (!small (i+1) d || small i a) && (d.val == 25 || fall)
  | .branch _ j => (!guard j || guard i) && fall
  | .jump j => !guard j || guard i
  | .halt _ => true
  | .rand .. => false

def validCode : ℕ → Program .standard 48 → Bool
  | _, [] => true
  | i, o::l => ok i o && validCode (i+1) l

set_option maxRecDepth 120000 in
set_option maxHeartbeats 5000000 in
theorem checked : validCode 0 inner = true := by decide +kernel

end DFVS.Flat.RecRAM
