import DFVS.RamFlowBase

/-!
# An indexed capped-flow machine

The input gives a finite list of vertices and a finite list of wire indices.
A list is used only as a linked stack or as an input stream. An indexed
function is a bank with single-address reads and writes. The number of
control tags and registers is independent of the network size. One
transition is one elementary loop step, possibly doing several
constant-time reads, writes and tests. No transition iterates over a row,
copies a bank, or computes the length of a list.

Initialization clears each row head and constructs both orientations in
one pass over the wires. A discovery writes its entering dart and pushes
one row pointer. To augment, the program follows these pointers backwards,
putting the darts onto a stack. A forward pass over this stack updates the
single flow bank. The outer loop counter is the remaining budget.
-/

namespace DFVS.RamFlow
open Flow Finset Function
universe u
variable {N E : Type u}

def origin (g : Network N E) (d : Dart E) : N :=
  if d.1 then g.tail d.2 else g.head d.2

def target (g : Network N E) (d : Dart E) : N :=
  if d.1 then g.head d.2 else g.tail d.2

def usable (g : Network N E) (f : E → ℕ) (d : Dart E) : Bool :=
  if d.1 then decide (f d.2 < g.cap d.2) else decide (0 < f d.2)

variable [DecidableEq N] [DecidableEq E]

def write (f : E → ℕ) (d : Dart E) : E → ℕ :=
  update f d.2 (if d.1 then f d.2 + 1 else f d.2 - 1)

def prepend (g : Network N E) (r : Rows N E) (d : Dart E) : Rows N E :=
  let v := origin g d
  update r v (d :: r v)

def loadWire (g : Network N E) (r : Rows N E) (e : E) : Rows N E :=
  prepend g (prepend g r (true,e)) (false,e)

structure Banks (N E : Type u) where
  rows : Rows N E
  flow : E → ℕ
  parent : Parent N E

/-- Package the bank update in a state record. This also makes Lean's
evaluator save the old row head at insertion time, rather than expanding
a function-valued update at each later read. -/
private def addCell (g : Network N E) (w : Banks N E) (d : Dart E) : Banks N E :=
  let v := origin g d
  {w with rows := update w.rows v (d :: w.rows v)}

def blank : Banks N E := ⟨fun _ => [], fun _ => 0, fun _ => none⟩

abbrev Pending (E : Type u) := List (List (Dart E))

inductive PC (N E : Type u) where
  | wipe (left : List N)
  | load (left : List E)
  | clear (left : List N)
  | scan (todo : Pending E)
  | back (v : N) (path : List (Dart E))
  | send (path : List (Dart E))
  | halt (success : Bool)

/-- The budget register, control and three mutable banks. -/
abbrev State (N E : Type u) := ℕ × PC N E × Banks N E

def initial (vs : List N) (p : ℕ) (w : Banks N E) : State N E := (p,.wipe vs,w)

/-- One elementary loop step. The cursor in a scan is the first row
pointer on the stack. Popping an empty row is itself a step. -/
def step (g : Network N E) (vs : List N) (es : List E) (start : E → ℕ) : State N E → State N E
  | (p,.wipe (v :: tail),w) => (p,.wipe tail,{w with rows := update w.rows v []})
  | (p,.wipe [],w) => (p,.load es,w)
  | (p,.load (e :: tail),w) =>
    let z := addCell g (addCell g w (true,e)) (false,e)
    (p,.load tail,{z with flow := update w.flow e (start e)})
  | (p,.load [],w) => (p,.clear vs,w)
  | (p,.clear (v :: tail),w) => (p,.clear tail,{w with parent := update w.parent v none})
  | (p,.clear [],w) =>
    (p,.scan [w.rows g.src],{w with parent := update w.parent g.src (some none)})
  | (p,.scan ([] :: rest),w) => (p,.scan rest,w)
  | (p,.scan ((d :: tail) :: rest),w) =>
    let y := target g d
    if usable g w.flow d && (w.parent y).isNone then
      (p,.scan (w.rows y :: tail :: rest),{w with parent := update w.parent y (some (some d))})
    else (p,.scan (tail :: rest),w)
  | (p,.scan [],w) =>
    if (w.parent g.dst).isNone then (p,.halt true,w)
    else if p = 0 then (p,.halt false,w) else (p-1,.back g.dst [],w)
  | (p,.back v path,w) =>
    match w.parent v with
    | some (some d) => (p,.back (origin g d) (d :: path),w)
    | _ => (p,.send path,w)
  | (p,.send (d :: path),w) =>
    let old := w.flow d.2
    let value := if d.1 then old+1 else old-1
    (p,.send path,{w with flow := update w.flow d.2 value})
  | (p,.send [],w) => (p,.clear vs,w)
  | (p,.halt ok,w) => (p,.halt ok,w)

def output : State N E → Option (Result N E)
  | (_,.halt true,w) => some ⟨w.flow,w.parent⟩
  | _ => none

/-- External fuel for executing the deterministic program. Both lengths
are taken once, outside the machine. The control never reads this clock. -/
def deadline (n m p : ℕ) := n + m + 2 + (p+1)*(4*n + 2*m + 3)

def run (g : Network N E) (vs : List N) (es : List E) (start : E → ℕ) (p : ℕ)
    (w : Banks N E) : State N E :=
  (step g vs es start)^[deadline vs.length es.length p] (initial vs p w)

def solveWith (g : Network N E) (vs : List N) (es : List E) (p : ℕ) :
    Option (Result N E) := output (run g vs es (fun _ => 0) p blank)

def solve (g : Network N E) (vs : List N) (es : List E) (p : ℕ) : Option (E → ℕ) :=
  (solveWith g vs es p).map Result.flow

/-- Budget zero triggers exactly one search and no flow updates, including
when the destination is reachable. Both exits retain the parent table. -/
def reach (g : Network N E) (vs : List N) (es : List E) (f : E → ℕ) : Parent N E :=
  (run g vs es f 0 blank).2.2.parent

/-- Bound on the actual iterations of the program. -/
def Within (g : Network N E) (vs : List N) (es : List E) (start : E → ℕ)
    (s t : State N E) (b : ℕ) : Prop :=
  ∃ j ≤ b, (step g vs es start)^[j] s = t

variable {g : Network N E} {vs : List N} {es : List E} {start : E → ℕ} {s t z : State N E}
  {i j : ℕ}

theorem Within.refl (s : State N E) : Within g vs es start s s 0 :=
  ⟨0,le_rfl,rfl⟩

theorem Within.tick (h : Within g vs es start (step g vs es start s) t i) :
    Within g vs es start s t (i+1) := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k+1,Nat.succ_le_succ hk,he⟩

theorem Within.trans (h : Within g vs es start s t i) (h' : Within g vs es start t z j) :
    Within g vs es start s z (i+j) := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨l,hl,he'⟩ := h'
  exact ⟨l+k,by omega,by rw [iterate_add_apply,he,he']⟩

theorem Within.mono (h : Within g vs es start s t i) (hi : i ≤ j) :
    Within g vs es start s t j := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk.trans hi,he⟩

end DFVS.RamFlow
