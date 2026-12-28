import Mathlib.Logic.Function.Iterate

/-!
# Subroutine calls and word operations

A running configuration holds a control location and a stack of return
addresses with saved locals. Calls push one frame. A return consumes one
transition, also at the outer level. No time counter is used for control.
The types index the kind of value passed back to the caller.

Elementary steps are specified at each routine. Lists represent linked
cells, tables represent indexed banks, and their values in a frame are
pointers. The loop that fills each list or bank accounts for its writes.
-/
namespace DFVS.Indexed

inductive Code : Type → Type 1
  | ret {α} (x : α) : Code α
  | step {α} (resume : Unit → Code α) : Code α
  | call {α β} (sub : Code β) (resume : β → Code α) : Code α

namespace Code
variable {α β γ : Type}

instance : Pure Code := ⟨ret⟩
instance : Bind Code := ⟨call⟩

def eval : ∀ {α : Type}, Code α → α × ℕ
  | _, .ret x => (x,1)
  | _, .step f =>
    let r := eval (f ())
    (r.1,r.2+1)
  | _, .call p f =>
    let r := eval p
    let s := eval (f r.1)
    (s.1,r.2+s.2+1)

def val (p : Code α) := p.eval.1
def time (p : Code α) := p.eval.2

@[simp] theorem val_ret (x : α) : (ret x).val = x := rfl
@[simp] theorem val_pure (x : α) : (pure x : Code α).val = x := rfl
@[simp] theorem time_ret (x : α) : (ret x).time = 1 := rfl
@[simp] theorem time_pure (x : α) : (pure x : Code α).time = 1 := rfl
@[simp] theorem val_step (f : Unit → Code α) : (step f).val = (f ()).val := rfl
@[simp] theorem time_step (f : Unit → Code α) : (step f).time = (f ()).time + 1 := rfl
@[simp] theorem val_bind (p : Code β) (f : β → Code α) :
    (p >>= f).val = (f p.val).val := rfl
@[simp] theorem time_bind (p : Code β) (f : β → Code α) :
    (p >>= f).time = p.time + (f p.val).time + 1 := rfl

inductive Stack (α : Type) : Type → Type 1 where
  | nil : Stack α α
  | push {β γ : Type} (pc : γ → Code β) (tail : Stack α β) : Stack α γ

inductive Config (α : Type) : Type 1 where
  | run {β : Type} (pc : Code β) (stack : Stack α β)
  | done (out : α)

def next : Config α → Config α
  | .done x => .done x
  | .run (.ret x) .nil => .done x
  | .run (.ret x) (.push f s) => .run (f x) s
  | .run (.step f) s => .run (f ()) s
  | .run (.call p f) s => .run p (.push f s)

def resume (s : Stack α β) (x : β) : Config α :=
  match s with
  | .nil => .done x
  | .push f t => .run (f x) t

open Function

theorem running (p : Code β) (s : Stack α β) :
    next^[p.time] (.run p s) = resume s p.val ∧
    ∀ i < p.time, ∀ x, next^[i] (.run p s) ≠ .done x := by
  induction p with
  | ret x =>
    constructor
    · cases s <;> rfl
    · intro i hi
      rw [time_ret] at hi
      rw [show i = 0 by omega]
      exact fun _ h => nomatch h
  | step f ih =>
    simp only [time_step,val_step,iterate_succ_apply,next]
    refine ⟨(ih () s).1,?_⟩
    rintro (_|i) hi x
    · exact fun h => nomatch h
    · rw [iterate_succ_apply,next]
      exact (ih () s).2 i (by omega) x
  | call p f i j =>
    have hp := i (.push f s)
    have hf := j p.val s
    change next^[p.time + (f p.val).time + 1] _ = resume s (f p.val).val ∧
      ∀ m < p.time + (f p.val).time + 1, ∀ x, _ ≠ Config.done x
    constructor
    · rw [iterate_succ_apply,next,Nat.add_comm p.time,iterate_add_apply,hp.1,resume]
      exact hf.1
    · rintro (_|m) hm x
      · exact fun h => nomatch h
      rw [iterate_succ_apply,next]
      by_cases h : m < p.time
      · exact hp.2 m h x
      · rw [← Nat.sub_add_cancel (Nat.le_of_not_lt h),iterate_add_apply,hp.1,resume]
        exact hf.2 _ (by omega) x

theorem first (p : Code α) :
    next^[p.time] (.run p .nil) = .done p.val ∧
    ∀ i < p.time, ∀ x, next^[i] (.run p .nil) ≠ .done x :=
  running p .nil


def clock (f : α → α) : ℕ → α → Code α
  | 0, x => .ret x
  | t+1, x => .step fun _ => clock f t (f x)

@[simp] theorem val_clock (f : α → α) (t : ℕ) (x : α) : (clock f t x).val = f^[t] x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [clock,val_step,ih,iterate_succ_apply]

@[simp] theorem time_clock (f : α → α) (t : ℕ) (x : α) : (clock f t x).time = t+1 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [clock,time_step,ih]

/-- Read the head, advance one link and update the accumulator. -/
def scan (f : β → α → β) : List α → β → Code β
  | [], z => .ret z
  | x::xs, z => .step fun _ => scan f xs (f z x)

@[simp] theorem val_scan (f : β → α → β) (xs : List α) (z : β) :
    (scan f xs z).val = xs.foldl f z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih => rw [scan,val_step,ih,List.foldl_cons]

@[simp] theorem time_scan (f : β → α → β) (xs : List α) (z : β) :
    (scan f xs z).time = xs.length+1 := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih => rw [scan,time_step,ih,List.length_cons]

/-- Traverse a list from the tail up, saving one pointer per frame. -/
def back (f : α → β → β) (z : β) : List α → Code β
  | [] => .ret z
  | x::xs => do
    let y ← back f z xs
    return f x y

@[simp] theorem val_back (f : α → β → β) (z : β) (xs : List α) :
    (back f z xs).val = xs.foldr f z := by
  induction xs <;> simp_all [back]

@[simp] theorem time_back (f : α → β → β) (z : β) (xs : List α) :
    (back f z xs).time = 2*xs.length+1 := by
  induction xs <;> simp_all [back] <;> omega


def map (f : α → β) (xs : List α) := back (fun x ys => f x :: ys) [] xs
def keep (f : α → Bool) (xs : List α) := back (fun x ys => if f x then x::ys else ys) [] xs
def keepMap (f : α → Option β) (xs : List α) :=
  back (fun x ys => match f x with | none => ys | some y => y::ys) [] xs

@[simp] theorem val_map (f : α → β) (xs : List α) : (map f xs).val = xs.map f := by
  simp only [map,val_back]
  induction xs <;> simp_all

@[simp] theorem val_keep (f : α → Bool) (xs : List α) : (keep f xs).val = xs.filter f := by
  simp only [keep,val_back]
  induction xs <;> simp_all [List.filter_cons]

@[simp] theorem val_keepMap (f : α → Option β) (xs : List α) :
    (keepMap f xs).val = xs.filterMap f := by
  simp only [keepMap,val_back]
  induction xs <;> simp_all [List.filterMap_cons] <;> split <;> simp_all

@[simp] theorem time_map (f : α → β) (xs : List α) : (map f xs).time = 2*xs.length+1 :=
  time_back _ _ _
@[simp] theorem time_keep (f : α → Bool) (xs : List α) : (keep f xs).time = 2*xs.length+1 :=
  time_back _ _ _
@[simp] theorem time_keepMap (f : α → Option β) (xs : List α) :
    (keepMap f xs).time = 2*xs.length+1 := time_back _ _ _

def size (xs : List α) := back (fun _ n => n+1) 0 xs

@[simp] theorem val_size (xs : List α) : (size xs).val = xs.length := by
  simp only [size,val_back]
  induction xs <;> simp_all
@[simp] theorem time_size (xs : List α) : (size xs).time = 2*xs.length+1 :=
  time_back _ _ _

end Code
end DFVS.Indexed
