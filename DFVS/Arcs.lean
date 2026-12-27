import DFVS.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
Corollary 10. Use an arbitrary finite type of arc identities so that loops
and parallel arcs are allowed. Replace each vertex by k+1 independent copies
and give every arc its own subdivision vertex. We prove both maps between
solutions, including the bound on the size of a projected solution.
-/

namespace DFVS.Arcs

open Finset

variable {V E : Type*} {tail head : E → V} {k : ℕ}

abbrev Node (V E : Type*) (k : ℕ) := (V × Fin (k+1)) ⊕ E

def remaining (tail head : E → V) (D : Finset E) (u v : V) : Prop :=
  ∃ e ∉ D, tail e = u ∧ head e = v

def FAS (tail head : E → V) (D : Finset E) : Prop := FVS (remaining tail head D) ∅

def subdivide (tail head : E → V) (k : ℕ) : Node V E k → Node V E k → Prop
  | .inl (u, _), .inr e => tail e = u
  | .inr e, .inl (v, _) => head e = v
  | _, _ => False

private def orig (head : E → V) : Node V E k → V
  | .inl a => a.1
  | .inr e => head e

variable {D : Finset E} {X : Finset (Node V E k)}

/-- A projected walk has positive length unless it merely moves from an arc
to a copy of its head. That exception is impossible for a closed walk. -/
private theorem project_walk (hd : ∀ e ∈ D, Sum.inr e ∈ X) {u v : Node V E k}
    (p : Pos (subdivide tail head k) X u v) :
    Pos (remaining tail head D) ∅ (orig head u) (orig head v) ∨
      (∃ e a, u = .inr e ∧ v = .inl a ∧ orig head u = orig head v) := by
  induction p with
  | @single v e =>
    rcases e with ⟨-, h, hv⟩
    cases u with
    | inl a =>
      cases v with
      | inl b => exact False.elim h
      | inr f =>
        exact .inl (.single ⟨notMem_empty _, ⟨f, fun hf => hv (hd f hf), h, rfl⟩, notMem_empty _⟩)
    | inr f =>
      cases v with
      | inl b => exact .inr ⟨f, b, rfl, rfl, h⟩
      | inr g => exact False.elim h
  | @tail v w q e ih =>
    rcases e with ⟨-, h, hw⟩
    cases v with
    | inl a =>
      cases w with
      | inl b => exact False.elim h
      | inr f =>
        have step : Pos (remaining tail head D) ∅ (orig head (.inl a : Node V E k))
            (orig head (.inr f : Node V E k)) :=
          .single ⟨notMem_empty _, ⟨f, fun hf => hw (hd f hf), h, rfl⟩, notMem_empty _⟩
        left
        rcases ih with ih | ⟨g, b, -, -, heq⟩
        · exact Pos.trans ih step
        · rw [heq]
          exact step
    | inr f =>
      cases w with
      | inr g => exact False.elim h
      | inl b =>
        rcases ih with ih | ⟨g, a, -, heq, -⟩
        · have he : orig head (.inr f : Node V E k) = orig head (.inl b : Node V E k) := h
          exact .inl (he ▸ ih)
        · cases heq

theorem toFVS (h : FAS tail head D) (hd : ∀ e ∈ D, Sum.inr e ∈ X) :
    FVS (subdivide tail head k) X := by
  intro u p
  rcases project_walk hd p with p' | ⟨e, a, rfl, he, -⟩
  · exact h _ p'
  · cases he

variable [DecidableEq V] [DecidableEq E]

def lift (k : ℕ) (D : Finset E) : Finset (Node V E k) := D.image Sum.inr

theorem lift_fvs (h : FAS tail head D) (k : ℕ) :
    FVS (subdivide tail head k) (lift k D) :=
  toFVS h (fun _ he => mem_image_of_mem _ he)

@[simp] theorem lift_card (k : ℕ) (D : Finset E) :
    (lift (V := V) k D).card = D.card := card_image_of_injective _ Sum.inr_injective

/-- At budget k, every original vertex retains a copy. -/
theorem survivor (h : X.card ≤ k) (v : V) :
    ∃ i : Fin (k+1), Sum.inl (v, i) ∉ X := by
  by_contra! hn
  let f := fun i : Fin (k+1) => (Sum.inl (v, i) : Node V E k)
  have hf : Function.Injective f := by intro i j he; simpa [f] using he
  have hs : univ.image f ⊆ X := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    exact hn i
  have hh := (card_le_card hs).trans h
  rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at hh
  omega

variable [Fintype E]

def project (X : Finset (Node V E k)) : Finset E :=
  univ.filter (fun e => Sum.inr e ∈ X)

@[simp] theorem mem_project {e : E} : e ∈ project X ↔ Sum.inr e ∈ X := by
  simp [project]

theorem project_card (X : Finset (Node V E k)) : (project X).card ≤ X.card := by
  rw [← lift_card (V := V) k (project X)]
  apply card_le_card
  intro a ha
  obtain ⟨e, he, rfl⟩ := mem_image.mp ha
  exact mem_project.mp he

private theorem lift_walk (f : V → Fin (k+1)) (hf : ∀ v, Sum.inl (v, f v) ∉ X)
    {u v : V} (p : Pos (remaining tail head (project X)) ∅ u v) :
    Pos (subdivide tail head k) X (.inl (u, f u)) (.inl (v, f v)) := by
  have edge (a b) (e : remaining tail head (project X) a b) :
      Pos (subdivide tail head k) X (.inl (a, f a)) (.inl (b, f b)) := by
    obtain ⟨i, hi, hat, hbh⟩ := e
    have hi' : Sum.inr i ∉ X := fun h => hi (mem_project.mpr h)
    have h : Pos (subdivide tail head k) X (.inl (a, f a)) (.inr i) :=
      .single ⟨hf a, hat, hi'⟩
    exact .tail h ⟨hi', hbh, hf b⟩
  induction p with
  | single e => exact edge _ _ e.2.1
  | tail _ e ih => exact Pos.trans ih (edge _ _ e.2.1)

theorem toFAS (hX : FVS (subdivide tail head k) X) (hk : X.card ≤ k) :
    FAS tail head (project X) := by
  choose f hf using survivor hk
  exact fun _ p => hX _ (lift_walk f hf p)

/-- Correctness of the reduction for directed multigraphs. -/
theorem reduction (tail head : E → V) (k : ℕ) :
    (∃ D : Finset E, D.card ≤ k ∧ FAS tail head D) ↔
      ∃ X : Finset (Node V E k), X.card ≤ k ∧ FVS (subdivide tail head k) X := by
  constructor
  · rintro ⟨D, hd, h⟩
    exact ⟨lift k D, (lift_card k D).le.trans hd, lift_fvs h k⟩
  · rintro ⟨X, hx, h⟩
    exact ⟨project X, (project_card X).trans hx, toFAS h hx⟩

variable [Fintype V]

omit [DecidableEq V] [DecidableEq E] in
theorem vertex_count (k : ℕ) :
    Fintype.card (Node V E k) = (k+1) * Fintype.card V + Fintype.card E := by
  simp [Node, Fintype.card_sum, Fintype.card_prod, Nat.mul_comm]

open scoped Classical

omit [DecidableEq V] [DecidableEq E] in
/-- Distinct arc identities remain distinct even for equal endpoints. -/
theorem arc_count (tail head : E → V) (k : ℕ) :
    (univ.filter (fun a : Node V E k × Node V E k => subdivide tail head k a.1 a.2)).card =
      2 * (k+1) * Fintype.card E := by
  let f : (Bool × Fin (k+1)) × E → Node V E k × Node V E k :=
    fun p => if p.1.1 then (.inl (tail p.2, p.1.2), .inr p.2)
      else (.inr p.2, .inl (head p.2, p.1.2))
  have hf : Function.Injective f := by
    rintro ⟨⟨b,i⟩,e⟩ ⟨⟨b',j⟩,e'⟩ h
    cases b <;> cases b' <;> simp [f] at h ⊢ <;> simp_all
  have hr : univ.filter (fun a : Node V E k × Node V E k => subdivide tail head k a.1 a.2)
      = univ.image f := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rcases a with ⟨⟨v,i⟩ | e, ⟨w,j⟩ | g⟩ <;> simp only [subdivide] <;> intro h
      · contradiction
      · exact ⟨((true,i),g), by simp [f,h]⟩
      · exact ⟨((false,j),e), by simp [f,h]⟩
      · contradiction
    · rintro ⟨⟨⟨b,i⟩,e⟩, rfl⟩
      cases b <;> simp [f, subdivide]
  rw [hr, card_image_of_injective _ hf, card_univ]
  simp [Fintype.card_prod]

end DFVS.Arcs
