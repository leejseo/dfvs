import DFVS.FlowBasic

/-!
# Capped integral flow and the farthest minimum-cut side

The search relation contains forward arcs with unused capacity and reverse
arcs with positive flow. Each augmenting path visits distinct vertices and
sends one unit. The cut invariant below tracks every source–sink cut at
once. A failed search returns exactly the vertices unable to reach the sink.
-/
open Finset Relation

namespace DFVS.Flow.Network

universe u
variable {N E : Type u} {g : Network N E} {f f' f'' : E → ℕ}
  {x y s t : N} {A : Finset N} {e : E}

/-- Residual adjacency, allowing parallel arcs and reverse traversal. -/
def Arc (g : Network N E) (f : E → ℕ) (x y : N) : Prop :=
  ∃ e, (g.tail e = x ∧ g.head e = y ∧ f e < g.cap e) ∨
       (g.head e = x ∧ g.tail e = y ∧ 0 < f e)

abbrev Can (g : Network N E) (f : E → ℕ) := ReflTransGen (g.Arc f)

variable [DecidableEq N] [DecidableEq E]

/-- One residual arc and its flow update. -/
def Move (g : Network N E) (f : E → ℕ) (x y : N) (f' : E → ℕ) : Prop :=
  ∃ e z, f' = Function.update f e z ∧
    ((g.tail e = x ∧ g.head e = y ∧ f e < g.cap e ∧ z = f e + 1) ∨
     (g.head e = x ∧ g.tail e = y ∧ 0 < f e ∧ z + 1 = f e))

/-- A simple augmenting path from s, with A the set of visited vertices. -/
inductive Path (g : Network N E) (f : E → ℕ) (s : N) :
    N → (E → ℕ) → Finset N → Prop
  | start : Path g f s s f {s}
  | extend {x y : N} {f' f'' : E → ℕ} {A : Finset N} : Path g f s x f' A → y ∉ A → Move g f' x y f'' →
      Path g f s y f'' (insert y A)

theorem Path.mem (h : g.Path f s t f' A) : t ∈ A := by
  cases h with
  | start => exact mem_singleton_self _
  | extend => exact mem_insert_self ..

theorem Path.initial (h : g.Path f s t f' A) (hx : x ∈ A) :
    ∃ f'' B, g.Path f s x f'' B := by
  induction h with
  | start =>
    rw [mem_singleton.mp hx]
    exact ⟨_,_,.start⟩
  | extend h hy hm ih =>
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨_,_,.extend h hy hm⟩
    · exact ih hx

/-- Arcs incident with a fresh vertex have their original flow. -/
theorem Path.fresh (h : g.Path f s t f' A) (hx : x ∉ A)
    (he : g.head e = x ∨ g.tail e = x) : f' e = f e := by
  induction h with
  | start => rfl
  | @extend a b p q S h hb hm ih =>
    obtain ⟨d,z,rfl,hd⟩ := hm
    have hxa : x ∉ S := fun hh => hx (mem_insert_of_mem hh)
    have hxb : x ≠ b := fun hh => hx (mem_insert.mpr (.inl hh))
    have hneq : e ≠ d := by
      rintro rfl
      have hax : a ≠ x := fun he => hxa (he ▸ h.mem)
      rcases hd with ⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩ <;> rcases he with he|he <;> grind
    rw [Function.update_of_ne hneq,ih hxa]

private theorem Path.fresh_move (h : g.Path f s t f' A) (hx : x ∉ A) (ha : g.Arc f t x) :
    ∃ q, g.Move f' t x q := by
  obtain ⟨e,he⟩ := ha
  rcases he with ⟨ht,he,hc⟩ | ⟨ht,he,hc⟩
  · have eq := h.fresh hx (.inl he)
    exact ⟨_,e,f' e+1,rfl,Or.inl ⟨ht,he,by omega,rfl⟩⟩
  · have eq := h.fresh hx (.inr he)
    exact ⟨_,e,f' e-1,rfl,Or.inr ⟨ht,he,by omega,by omega⟩⟩

/-- A residual walk admits augmentation along a simple path. Repeated
vertices are removed by taking the prefix ending at the earlier occurrence. -/
theorem path_of_can (h : g.Can f s t) : ∃ q B, g.Path f s t q B := by
  induction h with
  | refl => exact ⟨_,_,.start⟩
  | @tail x y _ ha ih =>
    obtain ⟨q,B,hq⟩ := ih
    by_cases hy : y ∈ B
    · exact hq.initial hy
    obtain ⟨q',hm⟩ := hq.fresh_move hy ha
    exact ⟨_,_,.extend hq hy hm⟩

def remaining (g : Network N E) (f : E → ℕ) (A : Finset N) (e : E) : ℕ :=
  if g.tail e ∈ A ∧ g.head e ∉ A then g.cap e - f e
  else if g.head e ∈ A ∧ g.tail e ∉ A then f e else 0

variable [Fintype E]

def residual (g : Network N E) (f : E → ℕ) (A : Finset N) :=
  ∑ e, g.remaining f A e

omit [Fintype E] [DecidableEq N] in
private theorem Move.bounded (hm : g.Move f x y f') (hf : ∀ e, f e ≤ g.cap e) :
    ∀ e, f' e ≤ g.cap e := by
  obtain ⟨d,z,rfl,h⟩ := hm
  intro e
  by_cases he : e = d
  · subst e
    rw [Function.update_self]
    have := hf d
    rcases h with ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ <;> omega
  · rw [Function.update_of_ne he]
    exact hf _

private theorem Move.crossing (hm : g.Move f x y f') (hf : ∀ e, f e ≤ g.cap e) (A : Finset N) :
    g.residual f' A + (if x ∈ A then 1 else 0) =
      g.residual f A + (if y ∈ A then 1 else 0) := by
  obtain ⟨e,z,rfl,h⟩ := hm
  have he : (∑ d ∈ univ.erase e, g.remaining (Function.update f e z) A d) =
      ∑ d ∈ univ.erase e, g.remaining f A d := by
    refine sum_congr rfl fun d hd => ?_
    simp only [remaining, Function.update_of_ne (mem_erase.mp hd).1]
  unfold residual
  rw [← sum_erase_add _ _ (mem_univ e), ← sum_erase_add _ (g.remaining f A) (mem_univ e),
    he, add_assoc, add_assoc]
  congr 1
  have := hf e
  rcases h with ⟨rfl,rfl,hc,hz⟩ | ⟨rfl,rfl,hc,hz⟩ <;>
    by_cases ht : g.tail e ∈ A <;> by_cases hh : g.head e ∈ A <;>
    simp [remaining,ht,hh] <;> omega

theorem Path.invariant (h : g.Path f s t f' A) (hf : ∀ e, f e ≤ g.cap e) :
    (∀ e, f' e ≤ g.cap e) ∧ ∀ X : Finset N,
      g.residual f' X + (if s ∈ X then 1 else 0) =
      g.residual f X + (if t ∈ X then 1 else 0) := by
  induction h with
  | start => exact ⟨hf, fun _ => rfl⟩
  | extend h _ hm ih =>
    refine ⟨hm.bounded ih.1,fun X => ?_⟩
    have := hm.crossing ih.1 X
    have := ih.2 X
    omega

/-- Capacity constraints and the cut equations for k units sent. -/
def Feasible (g : Network N E) (f : E → ℕ) (k : ℕ) : Prop :=
  (∀ e, f e ≤ g.cap e) ∧ ∀ X, g.Side X → g.cut X = g.residual f X + k

variable {k : ℕ}

omit [DecidableEq E] in
theorem zero_feasible (g : Network N E) : g.Feasible (fun _ => 0) 0 := by
  refine ⟨fun _ => Nat.zero_le _, fun X _ => ?_⟩
  simp [cut,residual,remaining]

theorem Feasible.augment (h : g.Feasible f k) (hp : g.Path f g.src g.dst f' A) :
    g.Feasible f' (k+1) := by
  obtain ⟨hf,hcut⟩ := hp.invariant h.1
  refine ⟨hf,fun X hx => ?_⟩
  have hc := hcut X
  rw [if_pos hx.1, if_neg hx.2, add_zero] at hc
  rw [h.2 _ hx,← hc]
  omega

omit [DecidableEq E] in
theorem Feasible.lower (h : g.Feasible f k) (hx : g.Side A) : k ≤ g.cut A := by
  rw [h.2 _ hx]
  exact Nat.le_add_left ..

end DFVS.Flow.Network
