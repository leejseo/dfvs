import DFVS.Exchange

/-!
The successful sweep and interval recovery (Sections 3.2 and 4).
C i is exactly the set deleted strictly above i. The new deletions of an
interval [a,c] are C (a-1) ∖ C c, so their disjointness and additive
cardinalities follow from antitonicity.
-/

namespace DFVS

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop}
variable {W Y : Finset V} {b : ℕ} {ρ : V → ℕ}

structure Sweep (G : V → V → Prop) (W : Finset V) (b : ℕ) where
  ρ : V → ℕ
  H : ℕ
  C : ℕ → Finset V
  positive : ∀ v ∈ W, 1 ≤ ρ v
  bounded : ∀ v ∈ W, ρ v ≤ H
  height : H ≤ W.card
  layers : ∀ i, 1 ≤ i → i ≤ H → (layer W ρ i).Nonempty
  start : C H = ∅
  anti : Antitone C
  budget : (C 0).card ≤ b
  disjoint : Disjoint (C 0) W
  fvs : FVS G (C 0)
  depth : IsDepth G W (C 0) ρ
  step : ∀ i, 1 ≤ i → i ≤ H →
    Important G W (C i) (layer W ρ i) (active W ρ i) (C (i-1) \ C i)

/-- Complete a partial sweep while preserving a compatible solution.
The recursion decreases the number of unprocessed layers. -/
private theorem finish_sweep (hW : FVS G W) (he : Extremal G W b ρ)
    (i : ℕ) {C : Finset V} (hd : Disjoint Y W) (hb : Y.card ≤ b)
    (hc : Compatible G W Y ρ) (hsub : C ⊆ Y) (hp : Processed G W C ρ i) :
    ∃ D : ℕ → Finset V, D i = C ∧ Antitone D ∧
      Disjoint (D 0) W ∧ (D 0).card ≤ b ∧ FVS G (D 0) ∧ IsDepth G W (D 0) ρ ∧
      ∀ j, 1 ≤ j → j ≤ i →
        Important G W (D j) (layer W ρ j) (active W ρ j) (D (j-1) \ D j) := by
  induction i generalizing Y C with
  | zero =>
    have hc' : Compatible G W C ρ := fun u _ hu hv => hp hu hv (he.positive u hu)
    have hC := hc'.fvs hW
    have hd' := Disjoint.mono_left hsub hd
    have hb' := (card_le_card hsub).trans hb
    exact ⟨fun _ => C, rfl, antitone_const, hd', hb', hC, he.rigid hd' hb' hC hc',
      fun j hj hj' => by omega⟩
  | succ i ih =>
    obtain ⟨Z, Y', hz, hsub', hd', hb', -, hc'⟩ := push_layer hW hd hc hsub hp
    obtain ⟨D, hDi, hanti, hdis, hcard, hF, hD, hstep⟩ :=
      ih hd' (hb'.trans hb) hc' hsub' (hp.advance hz.1)
    let E : ℕ → Finset V := fun j => if j ≤ i then D j else C
    have hE : E 0 = D 0 := if_pos (Nat.zero_le i)
    have hE' : Antitone E := by
      intro j k hjk
      by_cases hk : k ≤ i
      · simpa only [E, if_pos hk, if_pos (hjk.trans hk)] using hanti hjk
      by_cases hj : j ≤ i
      · simp only [E, if_neg hk, if_pos hj]
        apply le_trans _ (hanti hj)
        rw [hDi]
        exact subset_union_left
      · simp [E, hk, hj]
    refine ⟨E, if_neg (Nat.not_succ_le_self i), hE', by rw [hE]; exact hdis,
      by rw [hE]; exact hcard, by rw [hE]; exact hF, by rw [hE]; exact hD, ?_⟩
    intro j hj hj'
    rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
    · have hdZ : Disjoint Z C := Disjoint.mono_right subset_union_right hz.1.1
      have heq : (C ∪ Z) \ C = Z := by
        ext v
        simp only [mem_sdiff, mem_union]
        exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, disjoint_left.mp hdZ h⟩⟩
      simpa only [E, if_neg (Nat.not_succ_le_self i), Nat.add_sub_cancel,
        if_pos le_rfl, hDi, heq] using hz
    · have hj' : j ≤ i := Nat.le_of_lt_succ hlt
      simpa only [E, if_pos hj', if_pos ((Nat.sub_le j 1).trans hj')] using hstep j hj hj'

/-- Every solvable disjoint compression instance has a successful sequence
of important separators with the extremal terminal depths. -/
theorem sweep_exists (hW : FVS G W) (hY : FVS G Y) (hd : Disjoint Y W) (hb : Y.card ≤ b) :
    Nonempty (Sweep G W b) := by
  obtain ⟨X, ρ, hdX, hbX, hX, hc, he⟩ := extremal_exists hY hd hb
  obtain ⟨H, hm, hmax, hn⟩ := (he.rigid hdX hbX hX hc).height
  have hp : Processed G W ∅ ρ H := fun u _ hu _ h => False.elim (not_lt_of_ge (hmax u hu) h)
  obtain ⟨D, hD, ha, hdis, hcard, hF, hdρ, hs⟩ :=
    finish_sweep hW he H hdX hbX hc (empty_subset _) hp
  exact ⟨⟨ρ, H, D, he.positive, hmax, hm, hn, hD, ha, hcard, hdis, hF, hdρ, hs⟩⟩

namespace Sweep

variable (s : Sweep G W b) {a c : ℕ}

theorem deleted (hac : a ≤ c) :
    s.C c ∪ (s.C (a-1) \ s.C c) = s.C (a-1) :=
  union_sdiff_of_subset (s.anti ((Nat.sub_le _ _).trans hac))

theorem deleted_card (hac : a ≤ c) :
    (s.C (a-1) \ s.C c).card + (s.C c).card = (s.C (a-1)).card :=
  card_sdiff_add_card_eq_card (s.anti ((Nat.sub_le _ _).trans hac))

theorem no_arc {u v : V}
    (hu : u ∈ layer W s.ρ a) (hv : v ∈ layer W s.ρ a) : ¬ G u v := by
  intro e
  obtain ⟨hu, he⟩ := mem_layer.mp hu
  obtain ⟨hv, he'⟩ := mem_layer.mp hv
  have h := s.depth.compat hu hv
    (.single ⟨disjoint_left.mp s.disjoint.symm hu, e, disjoint_left.mp s.disjoint.symm hv⟩)
  omega

/-- Lemma 7. All terminals at and below layer a are reached from it as soon
as that layer is processed. Intersecting with U_c and P recovers the block. -/
theorem recover (ha : 1 ≤ a) (hac : a ≤ c) (hc : c ≤ s.H) (P : Finset V) :
    Reach G (s.C c ∪ (s.C (a-1) \ s.C c)) (layer W s.ρ a) ∩ active W s.ρ c ∩ P =
      block W s.ρ a c ∩ P := by
  rw [s.deleted hac]
  have hs := (s.step a ha (hac.trans hc)).1.2
  have hsub : s.C (a-1) ⊆ s.C 0 := s.anti (Nat.zero_le _)
  ext v
  simp only [mem_inter, mem_active, mem_block, and_congr_left_iff]
  intro _
  constructor
  · rintro ⟨hr, hv, hvc⟩
    obtain ⟨-, u, hu, p⟩ := mem_Reach.mp hr
    refine ⟨hv, ?_, hvc⟩
    rcases p with rfl | p
    · exact (mem_layer.mp hu).2.ge
    by_contra! hlt
    have hp : Pos G (s.C a ∪ (s.C (a-1) \ s.C a)) u v := by
      rw [s.deleted (le_refl a)]
      exact p
    exact disjoint_left.mp hs (mem_front.mpr ⟨u, hu, hp⟩) (mem_active.mpr ⟨hv, hlt.le⟩)
  · rintro ⟨hv, hav, hvc⟩
    obtain ⟨u, hu, p⟩ := s.depth.ancestor hv ha hav
    exact ⟨mem_Reach.mpr ⟨fun hm => disjoint_left.mp s.disjoint (hsub hm) hv, u, hu,
      p.imp_right fun q => q.mono hsub⟩, hv, hvc⟩

end Sweep
end DFVS
