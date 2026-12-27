import DFVS.Enumerate

/-!
# Lemma 8 and application of Theorem 11

Private gates can be eliminated. On the reachable side R of original vertices
we must pay for its whole outgoing boundary and one gate per terminal inside R.
The binary search in Enumerate covers all nondominated reachable sides.
-/

open Finset
namespace DFVS
namespace Cut
variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop}
  {W C S T R Y Z : Finset V} {p : ℕ}

def Feasible (G : V → V → Prop) (W S R : Finset V) :=
  Legal G W S ∅ R ∧ Internal G S R

noncomputable def gateSides (G : V → V → Prop) (W S T : Finset V) (p : ℕ) :
    Finset (Finset V) := by
  classical
  exact univ.filter fun R => Feasible G W S R ∧ price G T R ≤ p ∧
    ∀ Y, Feasible G W S Y → R ⊆ Y → price G T Y ≤ price G T R → Y ⊆ R

theorem mem_gateSides :
    R ∈ gateSides G W S T p ↔ Feasible G W S R ∧ price G T R ≤ p ∧
      ∀ Y, Feasible G W S Y → R ⊆ Y → price G T Y ≤ price G T R → Y ⊆ R := by
  classical
  simp [gateSides]

theorem gate_dominates (h : Feasible G W S R) (hp : price G T R ≤ p) :
    ∃ Y ∈ gateSides G W S T p, R ⊆ Y ∧ price G T Y ≤ price G T R := by
  classical
  let F : Finset (Finset V) := univ.filter fun Y => Feasible G W S Y ∧
    R ⊆ Y ∧ price G T Y ≤ price G T R
  have hf (Y : Finset V) : Y ∈ F ↔ Feasible G W S Y ∧ R ⊆ Y ∧ price G T Y ≤ price G T R :=
    by simp [F]
  obtain ⟨A,ha,hmax⟩ := F.exists_max_image card ⟨R,(hf R).mpr ⟨h,Subset.refl _,le_rfl⟩⟩
  obtain ⟨hA,hra,hcost⟩ := (hf A).mp ha
  refine ⟨A,mem_gateSides.mpr ⟨hA,hcost.trans hp,?_⟩,hra,hcost⟩
  intro Y hy hrY hcY
  exact (eq_of_subset_of_card_le hrY (hmax Y ((hf Y).mpr
    ⟨hy,Subset.trans hra hrY,hcY.trans hcost⟩))).ge

theorem projected (h : Legal G W S ∅ Y) :
    Feasible G W S (Reach G (boundary G Y) S) := by
  refine ⟨⟨src_reach (boundary_disjoint.mono_right h.1),?_,by simp⟩,reach_internal⟩
  intro u hu v hv hg
  have hvY := h.2.1 u (reach_projection h.1 hu) v hv hg
  exact reach_step hu (disjoint_left.mp boundary_disjoint.symm hvY) hg

theorem gateSides_card : (gateSides G W S T p).card ≤ 4^p := by
  have hsub : gateSides G W S T p ⊆ (sides G W S T ∅ p).image
      (fun Y => Reach G (boundary G Y) S) := by
    intro R hR
    obtain ⟨hr,hp,hmax⟩ := mem_gateSides.mp hR
    obtain ⟨Y,hY,hry,hcost⟩ := sides_cover.2 R hr.1 hp R (Subset.refl _) hr.2
    have hy : Legal G W S ∅ Y := (sides_cover.1 Y hY).1
    have hrp := internal_projection hr.2 hy.1 hry
    have hpr := hmax _ (projected hy) hrp ((price_projection hy.1).trans hcost)
    exact mem_image.mpr ⟨Y,hY,Subset.antisymm hpr hrp⟩
  exact (card_le_card hsub).trans (card_image_le.trans sides_card)

private theorem source_clean :
    Reach (residual G C) Z (S \ C) = Reach G (C ∪ Z) S := by
  rw [reach_residual sdiff_disjoint]
  ext v
  simp only [mem_Reach]
  refine and_congr_right fun hv => ⟨?_,?_⟩
  · rintro ⟨u,hu,hp⟩
    exact ⟨u,(mem_sdiff.mp hu).1,hp⟩
  · rintro ⟨u,hu,hp⟩
    refine ⟨u,mem_sdiff.mpr ⟨hu,?_⟩,hp⟩
    rcases hp with rfl | hp
    · exact fun h => hv (mem_union_left _ h)
    · exact fun h => hp.left (mem_union_left _ h)
end Cut

open Cut
variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop}
  {W C S T B Z : Finset V} {d s : ℕ}

/-- The deduplicated family of s-subsets obtained by charging d+s for
ordinary deletions and deleted terminal gates together. -/
noncomputable def candidate (G : V → V → Prop) (W C S T : Finset V) (d s : ℕ) :
    Finset (Finset V) :=
  if s = 0 then {∅} else
  (gateSides (residual G C) W (S \ C) T (d+s)).biUnion
    fun R => (R ∩ T).powersetCard s

theorem candidate_iff (hs : s ≠ 0) :
    B ∈ candidate G W C S T d s ↔
      ∃ R ∈ gateSides (residual G C) W (S \ C) T (d+s), B ⊆ R ∩ T ∧ B.card = s := by
  simp only [candidate,if_neg hs,mem_biUnion,mem_powersetCard]

theorem candidate_spec (hb : B ∈ candidate G W C S T d s) : B ⊆ T ∧ B.card = s := by
  by_cases hs : s = 0
  · simp [candidate,hs] at hb
    simp [hb,hs]
  obtain ⟨R,_,hr,hc⟩ := (candidate_iff hs).mp hb
  exact ⟨Subset.trans hr inter_subset_right,hc⟩

/-- Lemma 8, coverage. Existing deletions C are not charged to d. -/
theorem mem_candidate (hS : S ⊆ W) (_hT : T ⊆ W) (hz : Disjoint Z W) (hd : Z.card ≤ d)
    (hs : (Reach G (C ∪ Z) S ∩ T).card = s) :
    Reach G (C ∪ Z) S ∩ T ∈ candidate G W C S T d s := by
  by_cases he : s = 0
  · have hm := card_eq_zero.mp (hs.trans he)
    simp [candidate,he,hm]
  rw [← source_clean] at hs ⊢
  have hsrc : S \ C ⊆ W := Subset.trans sdiff_subset hS
  have hf : Feasible (residual G C) W (S \ C) (Reach (residual G C) Z (S \ C)) :=
    ⟨legal_reach hsrc hz,reach_internal⟩
  have hp : price (residual G C) T (Reach (residual G C) Z (S \ C)) ≤ d+s := by
    rw [price_eq,inter_comm T,hs]
    exact Nat.add_le_add_right ((card_le_card boundary_reach).trans hd) _
  obtain ⟨R,hR,hr,_⟩ := gate_dominates hf hp
  exact (candidate_iff he).mpr ⟨R,hR,inter_subset_inter hr (Subset.refl _),hs⟩

/-- Lemma 8, the coarse bound. -/
theorem card_candidate : (candidate G W C S T d s).card ≤ 8^(d+s) := by
  by_cases hs : s = 0
  · rw [candidate,if_pos hs,card_singleton]
    exact Nat.one_le_pow _ _ (by decide)
  rw [candidate,if_neg hs]
  let F := gateSides (residual G C) W (S \ C) T (d+s)
  have hc (R) (hr : R ∈ F) : ((R ∩ T).powersetCard s).card ≤ 2^(d+s) := by
    have h := (mem_gateSides.mp hr).2.1
    rw [price_eq,inter_comm T] at h
    have hsub : (R ∩ T).powersetCard s ⊆ (R ∩ T).powerset :=
      fun _ hm => mem_powerset.mpr (mem_powersetCard.mp hm).1
    refine (card_le_card hsub).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (card_biUnion_le_card_mul F (fun R => (R ∩ T).powersetCard s) _ hc).trans ?_
  refine (Nat.mul_le_mul_right _ (gateSides_card (G := residual G C) (W := W)
    (S := S \ C) (T := T) (p := d+s))).trans ?_
  rw [← mul_pow]
  exact le_rfl

/-- Theorem 11 for the very same family as Lemma 8. -/
theorem card_candidate_sharp (hp : 0 < d+s) :
    (candidate G W C S T d s).card ≤ 2^(d+s+1) * (2*(d+s)).choose s := by
  by_cases hs : s = 0
  · rw [candidate,if_pos hs,card_singleton,hs,Nat.choose_zero_right,Nat.mul_one]
    exact Nat.one_le_pow _ _ (by decide)
  apply trace_bound (residual G C) (S \ C) T _ _ _ hp
  intro B hb
  obtain ⟨R,hR,hb',hc⟩ := (candidate_iff hs).mp hb
  obtain ⟨hr,hcost,_⟩ := mem_gateSides.mp hR
  rw [price_eq] at hcost
  exact ⟨hc,R,hr.1.1,hb',hcost,hr.2⟩

/-- Appendix A, singleton remark. -/
theorem card_candidate_singleton :
    (candidate G W C S T d 1).card ≤ 2^d := by
  classical
  let F : Finset V := univ.filter fun t => {t} ∈ candidate G W C S T d 1
  have hsub : candidate G W C S T d 1 ⊆ F.image (fun t => {t}) := by
    intro B hb
    obtain ⟨t,rfl⟩ := card_eq_one.mp (candidate_spec hb).2
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
  refine ((card_le_card hsub).trans card_image_le).trans ?_
  apply single_trace_bound (residual G C) (S \ C) T d F
  intro t ht
  have hb : ({t} : Finset V) ∈ candidate G W C S T d 1 := (mem_filter.mp ht).2
  obtain ⟨R,hR,hb',_⟩ := (candidate_iff (by decide : 1 ≠ 0)).mp hb
  obtain ⟨hr,hcost,_⟩ := mem_gateSides.mp hR
  rw [price_eq] at hcost
  exact ⟨R,hr.1.1,singleton_subset_iff.mp hb',hcost,hr.2⟩

end DFVS
