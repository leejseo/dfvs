import DFVS.RamProgram
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fin.Basic

/-!
# Return addresses in a finite bank

The stack pointer is a word. A call writes one frame at the current
address and advances the pointer. A return reads the preceding cell.
The input and output types of a return label are static. The proof
that the label expects the current return type is erased. In particular
a return never searches the bank for a compatible frame.
-/
namespace DFVS.Indexed.Control
open Function Code

abbrev Word (w : ℕ) := Fin (2^w)

structure Frame where
  arg : Type
  out : Type
  jump : arg → Code out

abbrev Bank (w : ℕ) := Word w → Frame
variable {α β γ : Type} {w : ℕ}

def frame (f : β → Code γ) : Frame := ⟨β,γ,f⟩

def Stores (m : Bank w) : {β : Type} → Stack α β → ℕ → Prop
  | _, .nil, n => n = 0
  | _, .push f s, n => ∃ i : Word w, n = i.val+1 ∧ m i = frame f ∧ Stores m s i.val

theorem Stores.keep {s : Stack α β} {m : Bank w} {n : ℕ} (h : Stores m s n)
    (i : Word w) (hi : n ≤ i.val) (a : Frame) : Stores (update m i a) s n := by
  induction s generalizing n with
  | nil => exact h
  | push f s ih =>
    obtain ⟨j,rfl,hj,hs⟩ := h
    exact ⟨j,rfl,by rw [update_of_ne (show j ≠ i by intro e; subst j; omega),hj],
      ih hs (by omega)⟩

def Typed (m : Bank w) (sp : Word w) (α β : Type) : Prop :=
  ∃ s : Stack α β, Stores m s sp.val

theorem Typed.base {m : Bank w} {sp : Word w} (h : Typed m sp α β)
    (e : sp.val = 0) : β = α := by
  obtain ⟨s,hs⟩ := h
  cases s with
  | nil => rfl
  | push =>
    obtain ⟨i,hi,_⟩ := hs
    omega

theorem Typed.prev {m : Bank w} {sp : Word w} (h : Typed m sp α β)
    (i : Word w) (hi : sp.val = i.val+1) :
    β = (m i).arg ∧ Typed m i α (m i).out := by
  obtain ⟨s,hs⟩ := h
  cases s with
  | nil => change sp.val = 0 at hs; omega
  | push f t =>
    obtain ⟨j,hj,hf,ht⟩ := hs
    have : j = i := Fin.ext (by omega)
    subst j
    rw [hf]
    exact ⟨rfl,t,ht⟩

theorem Typed.save {m : Bank w} {sp : Word w} (h : Typed m sp α β)
    (f : γ → Code β) (e : sp.val+1 < 2^w) :
    Typed (update m sp (frame f)) ⟨sp.val+1,e⟩ α γ := by
  obtain ⟨s,hs⟩ := h
  exact ⟨.push f s,sp,rfl,update_self ..,hs.keep sp le_rfl _⟩

inductive Machine (w : ℕ) (α : Type) where
  | run {β : Type} (p : Code β) (m : Bank w) (sp : Word w) (ok : Typed m sp α β)
  | done (x : α)
  | overflow

def start (p : Code α) (m : Bank w) : Machine w α :=
  .run p m ⟨0,Nat.two_pow_pos _⟩ ⟨.nil,rfl⟩

def pop (m : Bank w) (i : Word w) (r : Frame) (x : β)
    (ok : β = r.arg ∧ Typed m i α r.out) : Machine w α :=
  .run (r.jump (cast ok.1 x)) m i ok.2

/-- Hardware supplies the all-ones word. A push tests this value before
adding one. Neither operand nor result has to encode the modulus. -/
abbrev Last (w : ℕ) := {x : Word w // x.val + 1 = 2^w}

def ones (w : ℕ) : Last w :=
  ⟨⟨2^w-1,by have := Nat.two_pow_pos w; omega⟩,by
    simp only; have := Nat.two_pow_pos w; omega⟩

def tickAt (high : Last w) : Machine w α → Machine w α
  | .done x => .done x
  | .overflow => .overflow
  | .run (.call p f) m sp ok =>
    if h : sp.val < high.val.val then
      have e : sp.val+1 < 2^w := by have := high.property; omega
      .run p (update m sp (frame f)) ⟨sp.val+1,e⟩ (ok.save f e)
    else .overflow
  | .run (.step f) m sp ok => .run (f ()) m sp ok
  | .run (.ret x) m sp ok =>
    if e : sp.val = 0 then .done (cast (ok.base e) x)
    else
      let i : Word w := ⟨sp.val-1,by omega⟩
      pop m i (m i) x (ok.prev i (by dsimp [i]; omega))


def tick : Machine w α → Machine w α := tickAt (ones w)

theorem tickAt_eq (high : Last w) : tickAt (α := α) high = tick := by
  have e : high = ones w := Subtype.ext (Fin.ext (by
    have := high.property
    have := (ones w).property
    omega))
  rw [e]; rfl

inductive Matches (t : ℕ) : Machine w α → Config α → Prop
  | run {β : Type} (p : Code β) (m : Bank w) (sp : Word w) (s : Stack α β)
      (h : Stores m s sp.val) (ht : sp.val ≤ t) :
      Matches t (.run p m sp ⟨s,h⟩) (.run p s)
  | done (x : α) : Matches t (.done x) (.done x)

private theorem return_to (x : β) (m : Bank w) (sp : Word w) (f : β → Code γ)
    (s : Stack α γ) (hs : Stores m s sp.val) (r : Frame) (e : r = frame f)
    (ok : β = r.arg ∧ Typed m sp α r.out) {t : ℕ} (ht : sp.val ≤ t) :
    Matches t (pop m sp r x ok) (.run (f x) s) := by
  subst r
  exact .run _ _ _ _ hs ht

theorem Matches.advance {t : ℕ} {z : Machine w α} {q : Config α} (h : Matches t z q)
    (room : t+1 < 2^w) : Matches (t+1) (tick z) (Code.next q) := by
  cases h with
  | done x => exact .done x
  | run p m sp s hs ht =>
    cases p with
    | step f => exact .run _ _ _ _ hs (by omega)
    | call p f =>
      simp only [tick,tickAt,Code.next,dif_pos (show sp.val < (ones w).val.val by have := (ones w).property; omega)]
      exact .run p (update m sp (frame f)) ⟨sp.val+1,by omega⟩ (.push f s) ⟨sp,rfl,update_self ..,hs.keep sp le_rfl _⟩ (Nat.succ_le_succ ht)
    | ret x =>
      cases s with
      | nil =>
        change sp.val = 0 at hs
        simp only [tick,tickAt,dif_pos hs,Code.next,cast_eq]
        exact .done x
      | push f s =>
        obtain ⟨j,hj,hf,hj'⟩ := hs
        simp only [tick,tickAt,dif_neg (show sp.val ≠ 0 by omega),Code.next]
        have e : (⟨sp.val-1,by omega⟩ : Word w) = j := Fin.ext (by simp [hj])
        simp only [e]
        exact return_to x m j f s hj' _ hf _ (by omega)

theorem simulate (p : Code α) (m : Bank w) {t : ℕ} (ht : t < 2^w) :
    Matches t (tick^[t] (start p m)) (Code.next^[t] (.run p .nil)) := by
  induction t with
  | zero => exact .run p m ⟨0,Nat.two_pow_pos _⟩ .nil rfl le_rfl
  | succ t ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact (ih (by omega)).advance ht

theorem first (p : Code α) (m : Bank w) (ht : p.time < 2^w) :
    tick^[p.time] (start p m) = .done p.val ∧
    ∀ t < p.time, tick^[t] (start p m) ≠ .overflow ∧
      ∀ y, tick^[t] (start p m) ≠ .done y := by
  constructor
  · have h := simulate p m ht
    rw [p.first.1] at h
    generalize tick^[p.time] (start p m) = z at h ⊢
    cases h
    rfl
  intro t h
  have ne := p.first.2 t h
  have he := simulate p m (h.trans ht)
  generalize tick^[t] (start p m) = z at he ⊢
  generalize Code.next^[t] (.run p .nil) = c at ne he
  cases he with
  | run => exact ⟨by simp,by simp⟩
  | done x => exact (ne x rfl).elim

end DFVS.Indexed.Control
