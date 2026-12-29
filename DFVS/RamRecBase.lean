import DFVS.RamEnd

/-!
# A first-order controller for the recursive search

The parent stores the current graph, the split and the budget. A waiting
frame contains either the pending right graph or the completed left answer.
An answer returns to the indicated frame without an executable continuation.
The type index of the stack records the vertex type of the current child.
-/

namespace DFVS.Indexed.RecControl

variable {V : Type}
abbrev Answer (V : Type) := Option (Mask V)

structure Task (V : Type) where
  ty : Fintype V
  eq : DecidableEq V
  d : Data V
  hd : d.Valid
  k : ℕ
  fuel : ℕ

structure Parent (V : Type) where
  task : Task V
  plan : Division V

abbrev Parent.L (p : Parent V) : Type := ↥(@read V p.task.ty p.plan.A)
abbrev Parent.R (p : Parent V) : Type := ↥(@read V p.task.ty p.plan.B)
variable {R : Type}

inductive Stack (Root : Type) : Type → Type 1
  | base : Stack Root Root
  | left {V : Type} (p : Parent V) (b : Task p.R) (s : Stack Root V) : Stack Root p.L
  | right {V : Type} (p : Parent V) (a : Answer p.L) (s : Stack Root V) : Stack Root p.R

inductive Machine (Root : Type) : Type 1
  | enter {V : Type} (t : Task V) (s : Stack Root V)
  | ret {V : Type} (x : Answer V) (s : Stack Root V)
  | done (x : Answer Root)

def Stack.height : {V : Type} → Stack R V → ℕ
  | _, .base => 0
  | _, .left _ _ s => s.height+1
  | _, .right _ _ s => s.height+1

def Machine.height : Machine R → ℕ
  | .enter _ s => s.height
  | .ret _ s => s.height
  | .done _ => 0

inductive Tag
  | leaf | fork | right | join | halt | idle
  deriving DecidableEq, Repr

inductive Branch (V : Type)
  | leaf (x : Answer V)
  | fork (p : Parent V) (a : Task p.L) (b : Task p.R)

def Task.split (t : Task V) : Code (Option (Division V)) :=
  @Data.split V t.ty t.eq t.d t.k

def Task.induce (t : Task V) (X : Mask V) :
    Code {d : Data ↥(@read V t.ty X) // d.Valid} :=
  letI := t.ty
  (t.d.induce X).certify Data.Valid (t.hd.induce X)

def Task.child (t : Task V) (X : Mask V) (k : ℕ) : Task ↥(@read V t.ty X) :=
  letI := t.eq
  let a := (t.induce X).val
  ⟨a.property.dictionary,inferInstance,a.val,a.property,k,t.fuel-1⟩

def Parent.join (p : Parent V) (a : Answer p.L) (b : Answer p.R) : Code (Answer V) :=
  letI := p.task.ty
  letI := p.task.eq
  p.task.d.join oracleFree p.task.k p.plan a b

def branch (t : Task V) : Branch V :=
  if t.fuel = 0 then .leaf none
  else if t.d.vs.isEmpty then .leaf (some zero)
  else match t.split.val with
    | none => .leaf none
    | some p => .fork ⟨t,p⟩ (t.child p.A p.budget) (t.child p.B p.budget)

def resume : {V : Type} → Stack R V → Answer V → Machine R
  | _, .base, x => .done x
  | _, .left p b s, x => .enter b (.right p x s)
  | _, .right p a s, y => .ret (p.join a y).val s

/-- One control transition may execute a fixed list of indexed subroutines.
Their transition counts are accounted for separately. -/
def tick : Machine R → Machine R
  | .enter t s =>
    match branch t with
    | .leaf x => .ret x s
    | .fork p a b => .enter a (.left p b s)
  | .ret x s => resume s x
  | .done x => .done x

def tag : Machine R → Tag
  | .enter t _ =>
    match branch t with
    | .leaf _ => .leaf
    | .fork .. => .fork
  | .ret _ .base => .halt
  | .ret _ (.left ..) => .right
  | .ret _ (.right ..) => .join
  | .done _ => .idle

def start (t : Task R) : Machine R := .enter t .base

end DFVS.Indexed.RecControl
