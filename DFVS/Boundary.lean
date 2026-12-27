import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Directed vertex cuts and farthest minimum sides -/

open Finset

namespace DFVS.Cut

variable {V : Type*} [Fintype V] [DecidableEq V] (G : V → V → Prop)

noncomputable def boundary (A : Finset V) : Finset V := by
  classical
  let arcs := (univ : Finset (V × V)).filter fun e => G e.1 e.2
  exact (arcs.filter fun e => e.1 ∈ A ∧ e.2 ∉ A).image Prod.snd

@[simp] theorem mem_boundary {A : Finset V} {v : V} :
    v ∈ boundary G A ↔ v ∉ A ∧ ∃ u ∈ A, G u v := by
  classical
  constructor
  · intro h
    obtain ⟨⟨u,w⟩,he,rfl⟩ := mem_image.mp h
    obtain ⟨he,hu,hw⟩ := mem_filter.mp he
    exact ⟨hw,u,hu,(mem_filter.mp he).2⟩
  · rintro ⟨hv,u,hu,hg⟩
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hg⟩,hu,hv⟩,rfl⟩

/-- D contains the vertices which still incur a boundary cost. U contains
the terminals which have not yet been recorded. -/
noncomputable def cost (D U A : Finset V) : ℕ :=
  (D ∩ boundary G A).card + (U ∩ A).card

private noncomputable def closedOut (D A : Finset V) :=
  (D ∩ boundary G A) ∪ (D ∩ A)

private theorem mem_closedOut {D A : Finset V} {v : V} :
    v ∈ closedOut G D A ↔ v ∈ D ∧ (v ∈ A ∨ ∃ u ∈ A, G u v) := by
  by_cases hv : v ∈ A <;> simp [closedOut, hv]

private theorem closedOut_card (D A : Finset V) :
    (closedOut G D A).card = (D ∩ boundary G A).card + (D ∩ A).card := by
  apply card_union_of_disjoint
  rw [disjoint_left]
  intro v hv hv'
  exact ((mem_boundary G).mp (mem_inter.mp hv).2).1 (mem_inter.mp hv').2

private theorem closedOut_mono {D A B : Finset V} (h : A ⊆ B) :
    closedOut G D A ⊆ closedOut G D B := by
  intro v hv
  rw [mem_closedOut] at hv ⊢
  exact ⟨hv.1, hv.2.imp (@h v) fun ⟨u,hu,hg⟩ => ⟨u,h hu,hg⟩⟩

private theorem closedOut_union (D A B : Finset V) :
    closedOut G D (A ∪ B) = closedOut G D A ∪ closedOut G D B := by
  apply Subset.antisymm
  · intro v hv
    rw [mem_closedOut] at hv
    rw [mem_union, mem_closedOut, mem_closedOut]
    rcases hv with ⟨hd, hab | ⟨u,hu,hg⟩⟩
    · exact (mem_union.mp hab).imp (fun ha => ⟨hd, .inl ha⟩) (fun hb => ⟨hd, .inl hb⟩)
    · exact (mem_union.mp hu).imp
        (fun ha => ⟨hd, .inr ⟨u,ha,hg⟩⟩) (fun hb => ⟨hd, .inr ⟨u,hb,hg⟩⟩)
  · exact union_subset (closedOut_mono G subset_union_left) (closedOut_mono G subset_union_right)

omit [Fintype V] in
private theorem inter_card_modular (D A B : Finset V) :
    (D ∩ (A ∪ B)).card + (D ∩ (A ∩ B)).card = (D ∩ A).card + (D ∩ B).card := by
  have e : D ∩ (A ∩ B) = (D ∩ A) ∩ (D ∩ B) := by
    ext v
    simp only [mem_inter]
    exact ⟨fun ⟨hd,ha,hb⟩ => ⟨⟨hd,ha⟩,hd,hb⟩, fun ⟨⟨hd,ha⟩,_,hb⟩ => ⟨hd,ha,hb⟩⟩
  rw [inter_union_distrib_left, e, card_union_add_card_inter]

theorem submodular (D U A B : Finset V) :
    cost G D U (A ∪ B) + cost G D U (A ∩ B) ≤ cost G D U A + cost G D U B := by
  have hi : closedOut G D (A ∩ B) ⊆ closedOut G D A ∩ closedOut G D B :=
    subset_inter (closedOut_mono G inter_subset_left) (closedOut_mono G inter_subset_right)
  have h := Nat.add_le_add_left (card_le_card hi) (closedOut G D (A ∪ B)).card
  rw [closedOut_union, card_union_add_card_inter, ← closedOut_union] at h
  simp only [closedOut_card] at h
  have hd := inter_card_modular D A B
  have hu := inter_card_modular U A B
  unfold cost
  omega

/-- Strict inequality above the current side is the only maximality property
needed by the proof. -/
def Farthest (D U A : Finset V) : Prop :=
  ∀ X : Finset V, A ⊂ X → cost G D U A < cost G D U X

theorem minSide (D U S : Finset V) :
    ∃ A : Finset V, S ⊆ A ∧ Farthest G D U A ∧
      ∀ X : Finset V, S ⊆ X → cost G D U A ≤ cost G D U X := by
  classical
  let P : Finset (Finset V) := univ.filter (S ⊆ ·)
  have hP (X : Finset V) : X ∈ P ↔ S ⊆ X := by simp [P]
  obtain ⟨B,hb,hm⟩ := P.exists_min_image (cost G D U) ⟨S,(hP S).mpr (Subset.refl _)⟩
  obtain ⟨A,ha,hmax⟩ := (P.filter (fun X => cost G D U X = cost G D U B)).exists_max_image
    card ⟨B,mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  have hmin (X : Finset V) (hx : S ⊆ X) : cost G D U A ≤ cost G D U X :=
    he ▸ hm X ((hP X).mpr hx)
  refine ⟨A,(hP A).mp ha,?_,hmin⟩
  intro X hx
  have hs := Subset.trans ((hP A).mp ha) hx.1
  refine lt_of_le_of_ne (hmin X hs) fun h => ?_
  exact (card_lt_card hx).not_ge (hmax X (mem_filter.mpr ⟨(hP X).mpr hs,h.symm.trans he⟩))

theorem farthest_le {D U A X : Finset V} (ha : Farthest G D U A) (h : A ⊆ X) :
    cost G D U A ≤ cost G D U X := by
  by_cases hh : X ⊆ A
  · rw [Subset.antisymm h hh]
  exact (ha X ⟨h,hh⟩).le

end DFVS.Cut
