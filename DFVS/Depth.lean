import DFVS.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Max

/-!
Depth layers (Section 3.1). We characterize the depth recurrence by a strict
ranking and a predecessor tight at every non-initial depth. The recurrence
determines every value on W uniquely. Minimizing the sum over *rankings* as
well as deletions gives both existence of the depths and rigidity.
-/

namespace DFVS

open Finset

variable {V : Type*} {G : V → V → Prop} {W X Y : Finset V} {ρ σ : V → ℕ} {b : ℕ}

def layer (W : Finset V) (ρ : V → ℕ) (i : ℕ) : Finset V :=
  W.filter (fun v => ρ v = i)

def active (W : Finset V) (ρ : V → ℕ) (i : ℕ) : Finset V :=
  W.filter (fun v => ρ v ≤ i)

def block (W : Finset V) (ρ : V → ℕ) (a c : ℕ) : Finset V :=
  W.filter (fun v => a ≤ ρ v ∧ ρ v ≤ c)

@[simp] theorem mem_layer {v : V} {i : ℕ} :
    v ∈ layer W ρ i ↔ v ∈ W ∧ ρ v = i := mem_filter

@[simp] theorem mem_active {v : V} {i : ℕ} :
    v ∈ active W ρ i ↔ v ∈ W ∧ ρ v ≤ i := mem_filter

@[simp] theorem mem_block {v : V} {a c : ℕ} :
    v ∈ block W ρ a c ↔ v ∈ W ∧ a ≤ ρ v ∧ ρ v ≤ c := mem_filter

def Compatible (G : V → V → Prop) (W X : Finset V) (ρ : V → ℕ) : Prop :=
  ∀ ⦃u v⦄, u ∈ W → v ∈ W → Pos G X u v → ρ u < ρ v

structure IsDepth (G : V → V → Prop) (W X : Finset V) (ρ : V → ℕ) : Prop where
  positive : ∀ v ∈ W, 1 ≤ ρ v
  compat : Compatible G W X ρ
  prev : ∀ v ∈ W, 1 < ρ v → ∃ u ∈ W, Pos G X u v ∧ ρ u + 1 = ρ v

theorem IsDepth.le (h : IsDepth G W X ρ) (hσ : ∀ v ∈ W, 1 ≤ σ v)
    (hc : Compatible G W X σ) (v : V) (hv : v ∈ W) : ρ v ≤ σ v := by
  by_cases h₁ : 1 < ρ v
  · obtain ⟨u, hu, huv, heq⟩ := h.prev v hv h₁
    have hle := h.le hσ hc u hu
    have hlt := hc hu hv huv
    omega
  · exact le_trans (le_of_not_gt h₁) (hσ v hv)
termination_by ρ v

theorem IsDepth.unique (h : IsDepth G W X ρ) (k : IsDepth G W X σ)
    (v : V) (hv : v ∈ W) : ρ v = σ v :=
  le_antisymm (h.le k.positive k.compat v hv) (k.le h.positive h.compat v hv)

theorem IsDepth.ancestor (h : IsDepth G W X ρ) {v : V} (hv : v ∈ W)
    {i : ℕ} (hi : 1 ≤ i) (hiv : i ≤ ρ v) :
    ∃ u ∈ layer W ρ i, u = v ∨ Pos G X u v := by
  rcases hiv.eq_or_lt with heq | hlt
  · exact ⟨v, mem_layer.mpr ⟨hv, heq.symm⟩, .inl rfl⟩
  obtain ⟨u, hu, huv, heq⟩ := h.prev v hv (by omega)
  obtain ⟨w, hw, hw'⟩ := h.ancestor hu hi (by omega)
  refine ⟨w, hw, .inr ?_⟩
  rcases hw' with rfl | hwu
  · exact huv
  · exact Relation.TransGen.trans hwu huv
termination_by ρ v

theorem IsDepth.height (h : IsDepth G W X ρ) :
    ∃ H ≤ W.card, (∀ v ∈ W, ρ v ≤ H) ∧
      ∀ i, 1 ≤ i → i ≤ H → (layer W ρ i).Nonempty := by
  rcases W.eq_empty_or_nonempty with rfl | hW
  · exact ⟨0, by simp, by simp, by intros; omega⟩
  obtain ⟨v, hv, hm⟩ := W.exists_max_image ρ hW
  have hn : ∀ i, 1 ≤ i → i ≤ ρ v → (layer W ρ i).Nonempty := by
    intro i hi hi'
    obtain ⟨u, hu, -⟩ := h.ancestor hv hi hi'
    exact ⟨u, hu⟩
  refine ⟨ρ v, ?_, hm, hn⟩
  have hsub : range (ρ v) ⊆ W.image (fun u => ρ u - 1) := by
    intro i hi
    obtain ⟨u, hu⟩ := hn (i+1) (by omega) (mem_range.mp hi)
    obtain ⟨hu, heq⟩ := mem_layer.mp hu
    exact mem_image.mpr ⟨u, hu, by omega⟩
  simpa using (card_le_card hsub).trans card_image_le

/-- The sum is minimal jointly over all legal deletions and positive rankings. -/
structure Extremal (G : V → V → Prop) (W : Finset V) (b : ℕ) (ρ : V → ℕ) : Prop where
  positive : ∀ v ∈ W, 1 ≤ ρ v
  minimal : ∀ (Y : Finset V) (σ : V → ℕ), Disjoint Y W → Y.card ≤ b → FVS G Y →
    (∀ v ∈ W, 1 ≤ σ v) → Compatible G W Y σ → ∑ v ∈ W, ρ v ≤ ∑ v ∈ W, σ v

/-- A first ranking is given by predecessor counts, including the vertex itself. -/
private theorem ranking_exists (W : Finset V) (hY : FVS G Y) :
    ∃ σ : V → ℕ, (∀ v ∈ W, 1 ≤ σ v) ∧ Compatible G W Y σ := by
  classical
  let pred := fun v => W.filter (fun u => Pos G Y u v)
  refine ⟨fun v => (pred v).card + 1, fun _ _ => Nat.succ_pos _, ?_⟩
  intro u v hu hv huv
  have hs : pred u ⊂ pred v := by
    constructor
    · intro a ha
      obtain ⟨ha, hau⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ha, Relation.TransGen.trans hau huv⟩
    · intro hsub
      exact hY u (mem_filter.mp (hsub (mem_filter.mpr ⟨hu, huv⟩))).2
  exact Nat.succ_lt_succ (card_lt_card hs)

theorem extremal_exists (hY : FVS G Y) (hd : Disjoint Y W) (hb : Y.card ≤ b) :
    ∃ X ρ, Disjoint X W ∧ X.card ≤ b ∧ FVS G X ∧ Compatible G W X ρ ∧ Extremal G W b ρ := by
  classical
  let feasible := fun n : ℕ => ∃ (X : Finset V) (σ : V → ℕ),
    Disjoint X W ∧ X.card ≤ b ∧ FVS G X ∧ (∀ v ∈ W, 1 ≤ σ v) ∧
      Compatible G W X σ ∧ ∑ v ∈ W, σ v = n
  obtain ⟨σ, hp, hc⟩ := ranking_exists W hY
  have hex : ∃ n, feasible n := ⟨_, Y, σ, hd, hb, hY, hp, hc, rfl⟩
  obtain ⟨X, ρ, hd', hb', hX, hp', hc', heq⟩ := Nat.find_spec hex
  refine ⟨X, ρ, hd', hb', hX, hc', hp', ?_⟩
  intro Z τ hdZ hbZ hZ hpZ hcZ
  rw [heq]
  exact Nat.find_min' hex ⟨Z, τ, hdZ, hbZ, hZ, hpZ, hcZ, rfl⟩

/-- Lemma 5. A compatible solution realizes the entire extremal depth recurrence.
If a predecessor is missing we can lower just the offending rank. -/
theorem Extremal.rigid (h : Extremal G W b ρ) (hd : Disjoint Y W) (hb : Y.card ≤ b)
    (hY : FVS G Y) (hc : Compatible G W Y ρ) : IsDepth G W Y ρ := by
  classical
  refine ⟨h.positive, hc, ?_⟩
  intro v hv hv'
  by_contra hnone
  let σ := fun u => if u = v then ρ v - 1 else ρ u
  have hle : ∀ u, σ u ≤ ρ u := by
    intro u
    unfold σ
    split <;> subst_vars <;> omega
  have hp : ∀ u ∈ W, 1 ≤ σ u := by
    intro u hu
    have := h.positive u hu
    unfold σ
    split <;> omega
  have hσ : Compatible G W Y σ := by
    intro u w hu hw huw
    have hlt := hc hu hw huw
    have hu' := hle u
    by_cases hwv : w = v
    · subst w
      have hne : ρ u + 1 ≠ ρ v := fun he => hnone ⟨u, hu, huw, he⟩
      have heq : σ v = ρ v - 1 := if_pos rfl
      omega
    · exact lt_of_le_of_lt hu' (by simpa [σ, hwv] using hlt)
  have hstrict : ∑ u ∈ W, σ u < ∑ u ∈ W, ρ u :=
    sum_lt_sum (fun u _ => hle u) ⟨v, hv, by simp [σ]; omega⟩
  exact (not_lt_of_ge (h.minimal Y σ hd hb hY hp hσ)) hstrict

end DFVS
