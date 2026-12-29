import DFVS.RamRecSafe

/-!
# Control trees and exact transition counts

The tree and the charge functions are specifications extracted from
the indexed computation. The dispatcher itself only needs tick. A
successful entry performs split and both inductions. Its three calls
are charged there, and the two recursive calls contribute one unit
each at the two successive returns. A terminal entry pays for its own
return, including a split call when that call failed. Moving the root
answer from the return register to the halt state is a separate tick.
-/
namespace DFVS.Indexed.RecControl
open Function
variable {R V : Type}

/-- The original indexed routine, with its actual disjoint solver. -/
def Task.search (t : Task V) : Code (Answer V) :=
  @Data.searchValid oracleFree t.fuel V t.ty t.eq t.d t.hd t.k

/-- Charges for the entry tests, calls and leaf returns. -/
def Task.overhead (t : Task V) : ℕ :=
  if t.fuel = 0 then 1
  else if t.d.vs.isEmpty then 1
  else match t.split.val with
    | none => 2
    | some _ => 3

/-- Time spent in split and, when successful, the two induced graphs. -/
def Task.prep (t : Task V) : ℕ :=
  if t.fuel = 0 then 0
  else if t.d.vs.isEmpty then 0
  else match t.split.val with
    | none => t.split.time
    | some p => t.split.time + (t.induce p.A).time + (t.induce p.B).time

def control : Machine R → ℕ
  | .enter t _ => t.overhead
  | .ret _ .base => 0
  | .ret _ (.left ..) => 1
  | .ret _ (.right ..) => 1
  | .done _ => 0

private def pending : {V : Type} → Stack R V → Answer V → ℕ
  | _, .base, _ => 0
  | _, .left .., _ => 0
  | _, .right p a _, y => (p.join a y).time

def primitive : Machine R → ℕ
  | .enter t _ => t.prep
  | .ret x s => pending s x
  | .done _ => 0

def charge (m : Machine R) := control m + primitive m

theorem task_spec (t : Task V) :
    match branch t with
    | .leaf x => t.search.val = x ∧ t.search.time = t.overhead + t.prep
    | .fork p a b =>
      t.search.val = (p.join a.search.val b.search.val).val ∧
      t.search.time = t.overhead + t.prep +
        (a.search.time + (1 + (b.search.time + ((1 + (p.join a.search.val b.search.val).time) + 0)))) := by
  obtain ⟨ty,eq,d,hd,k,f⟩ := t
  let _ := ty
  let _ := eq
  cases f with
  | zero => exact ⟨rfl,rfl⟩
  | succ f =>
    simp only [branch,Task.overhead,Task.prep,Task.search,Task.split,Nat.succ_ne_zero,
      ↓reduceIte,Data.searchValid]
    by_cases hvs : d.vs.isEmpty = true <;> simp only [hvs,Bool.false_eq_true,↓reduceIte]
    · exact ⟨rfl,rfl⟩
    rw [Code.val_bind,Code.time_bind]
    cases he : (d.split k).val with
    | none =>
      simp only [Code.val_pure,Code.time_pure]
      exact ⟨trivial,by omega⟩
    | some p =>
      simp only [Code.val_bind,Code.time_bind,Task.child,Task.induce,Parent.join,
        Nat.add_sub_cancel]
      exact ⟨trivial,by omega⟩

/-- A successful split always executes both subtrees, even when the first
one reports failure. -/
inductive Tree
  | leaf
  | fork (left right : Tree)
  deriving Repr

def tree {A : Type} (t : Task A) : Tree :=
  match _h : branch t with
  | .leaf _ => .leaf
  | .fork _ a b => .fork (tree a) (tree b)
termination_by t.fuel
decreasing_by
  · exact (fork_bounds _h).2.2.1.symm ▸ Nat.lt_succ_self _
  · exact (fork_bounds _h).2.2.2.1.symm ▸ Nat.lt_succ_self _

def Tree.events : Tree → List Tag
  | .leaf => [.leaf]
  | .fork a b => .fork :: (a.events ++ .right :: (b.events ++ [.join]))

def events (t : Task V) : List Tag := (tree t).events ++ [.halt]
def steps (t : Task V) : ℕ := (events t).length

/-- An exact trace, with the sum of the assigned charges. -/
inductive Trip : Machine R → List Tag → ℕ → Machine R → Prop
  | nil (m : Machine R) : Trip m [] 0 m
  | cons {m z : Machine R} {L : List Tag} {c : ℕ} (h : Trip (tick m) L c z) :
      Trip m (tag m :: L) (charge m + c) z

theorem Trip.append {m y z : Machine R} {L T : List Tag} {c d : ℕ}
    (h : Trip m L c y) (j : Trip y T d z) : Trip m (L ++ T) (c+d) z := by
  induction h with
  | nil => simpa using j
  | cons h ih =>
    rw [List.cons_append,Nat.add_assoc]
    exact .cons (ih j)

theorem Trip.one (m : Machine R) : Trip m [tag m] (charge m) (tick m) :=
  .cons (.nil _)

/-- The complete search segment is independent of the waiting stack.
In particular the returned child masks have the exact indexed values
required by the parent's join. -/
theorem subtree {A : Type} (t : Task A) (s : Stack R A) :
    Trip (.enter t s) (tree t).events t.search.time (.ret t.search.val s) := by
  have ht := task_spec t
  rw [tree]
  cases h : branch t with
  | leaf x =>
    rw [h] at ht
    obtain ⟨hv,hc⟩ := ht
    rw [hv,hc]
    simpa only [Tree.events,tick,h,tag,charge,control,primitive] using
      Trip.one (.enter t s)
  | fork p a b =>
    rw [h] at ht
    obtain ⟨hv,hc⟩ := ht
    rw [hv,hc]
    have jl : Trip (.ret (Root := R) b.search.val (.right p a.search.val s)) [.join]
        (1 + (p.join a.search.val b.search.val).time)
        (.ret (p.join a.search.val b.search.val).val s) := Trip.one _
    have rt := (subtree b (.right p a.search.val s)).append jl
    have mid := Trip.cons (m := .ret a.search.val (.left p b s)) rt
    have both := (subtree a (.left p b s)).append mid
    have first := Trip.one (.enter t s)
    rw [tick,tag,h] at first
    exact first.append both
termination_by t.fuel
decreasing_by
  · have := fork_bounds h; omega
  · have := fork_bounds h; omega

def trace : ℕ → Machine R → List Tag
  | 0, _ => []
  | i+1, m => tag m :: trace i (tick m)

def bill (price : Machine R → ℕ) : ℕ → Machine R → ℕ
  | 0, _ => 0
  | i+1, m => price m + bill price i (tick m)

theorem trip (t : Task R) :
    Trip (start t) (events t) t.search.time (.done t.search.val) :=
  (subtree t .base).append (Trip.one (.ret t.search.val .base))

namespace Trip
variable {m z : Machine R} {L : List Tag} {c : ℕ}

theorem run (h : Trip m L c z) : tick^[L.length] m = z := by
  induction h with
  | nil => rfl
  | cons h ih => rw [List.length_cons,iterate_succ_apply,ih]

theorem tags (h : Trip m L c z) : trace L.length m = L := by
  induction h with
  | nil => rfl
  | cons h ih => rw [List.length_cons,trace,ih]

theorem count (h : Trip m L c z) :
    bill control L.length m + bill primitive L.length m = c := by
  induction h with
  | nil => rfl
  | cons h ih =>
    rw [List.length_cons,bill,bill,charge]
    omega

private theorem active (h : Trip m L c z) (hz : ∀ x, z ≠ .done x) :
    (∀ x, m ≠ .done x) ∧ L.length ≤ bill control L.length m := by
  induction h with
  | nil => exact ⟨hz,le_rfl⟩
  | @cons m z L c h ih =>
    obtain ⟨hne,hle⟩ := ih hz
    have hp : 1 ≤ control m := by
      cases m with
      | done x => exact (hne _ rfl).elim
      | ret x s =>
        cases s with
        | base => exact (hne _ rfl).elim
        | left | right => exact le_rfl
      | enter t s =>
        simp only [control,Task.overhead]
        split
        · exact le_rfl
        split
        · exact le_rfl
        split <;> decide
    refine ⟨fun x e => hne x (by subst m; rfl),?_⟩
    rw [List.length_cons,bill]
    omega

end Trip

theorem trace_eq (t : Task R) : trace (steps t) (start t) = events t :=
  (trip t).tags

theorem exact_count (t : Task R) :
    bill control (steps t) (start t) + bill primitive (steps t) (start t) = t.search.time :=
  (trip t).count

theorem steps_eq (t : Task R) : steps t = (tree t).events.length+1 := by
  simp [steps,events]

theorem steps_le (t : Task R) : steps t ≤ t.search.time+1 := by
  have h := subtree t (Stack.base (Root := R))
  have hl := (h.active (fun _ e => by cases e)).2
  rw [steps_eq,← h.count]
  omega

theorem first (t : Task R) :
    tick^[steps t] (start t) = .done t.search.val ∧
    ∀ i < steps t, ∀ x, tick^[i] (start t) ≠ .done x := by
  refine ⟨(trip t).run,?_⟩
  intro i hi x h
  rw [steps_eq] at hi
  have he := (subtree t (Stack.base (Root := R))).run
  change tick^[(tree t).events.length] (start t) = _ at he
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hi)
  rw [hj,Nat.add_comm,iterate_add_apply,h,iterate_fixed (show tick (.done x) = .done x from rfl)] at he
  cases he

end DFVS.Indexed.RecControl
