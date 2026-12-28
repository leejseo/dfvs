import DFVS.Basic
import DFVS.Cut
import DFVS.MinCutTree

/-!
# Enumerating important separators and terminal traces

One binary branching argument works both for the auxiliary source used by
the layer sweep and for the private gates of Lemma 8. The side A contains
the sources. Its boundary consists of the vertices we delete. Each terminal
of T inside A costs one further gate. Protection and forbidden positive
destinations are enforced by closure conditions on the side.
-/

open Finset
namespace DFVS

namespace Cut
variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop}
  {W C S T U D A X R Z : Finset V} {p : ℕ}

noncomputable def sides (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :=
  (smallSides G W S T U p).family

theorem sides_card : (sides G W S T U p).card ≤ 4^p :=
  smallSides_spec.1

theorem sides_cover : Cover G S T p (Legal G W S U) (sides G W S T U p) :=
  smallSides_spec.2.2

theorem cover_exists (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :
    ∃ F : Finset (Finset V), F.card ≤ 4^p ∧ Cover G S T p (Legal G W S U) F :=
  ⟨sides G W S T U p,sides_card,sides_cover⟩

/-- Regard prior deletions as isolated vertices. -/
def residual (G : V → V → Prop) (C : Finset V) (u v : V) := u ∉ C ∧ G u v ∧ v ∉ C

omit [Fintype V] in
@[simp] theorem pos_residual {u v : V} :
    Pos (residual G C) Z u v ↔ Pos G (C ∪ Z) u v := by
  unfold Pos residual
  have he : (fun a b => a ∉ Z ∧ (a ∉ C ∧ G a b ∧ b ∉ C) ∧ b ∉ Z) =
      (fun a b => a ∉ C ∪ Z ∧ G a b ∧ b ∉ C ∪ Z) := by
    funext a b
    simp only [mem_union,not_or]
    exact propext ⟨fun ⟨az,⟨ac,e,bc⟩,bz⟩ => ⟨⟨ac,az⟩,e,bc,bz⟩,
      fun ⟨⟨ac,az⟩,e,bc,bz⟩ => ⟨az,⟨ac,e,bc⟩,bz⟩⟩
  rw [he]

theorem reach_residual (h : Disjoint S C) :
    Reach (residual G C) Z S = Reach G (C ∪ Z) S := by
  ext v
  simp only [mem_Reach,pos_residual]
  constructor
  · rintro ⟨hz,u,hu,hp⟩
    refine ⟨?_,u,hu,hp⟩
    rcases hp with rfl | hp
    · exact fun hh => (mem_union.mp hh).elim (disjoint_left.mp h hu) hz
    · exact hp.right
  · exact fun ⟨hz,hx⟩ => ⟨fun hh => hz (mem_union_right _ hh),hx⟩

omit [DecidableEq V] in
theorem src_reach (h : Disjoint Z S) : S ⊆ Reach G Z S :=
  fun u hu => mem_Reach.mpr ⟨disjoint_left.mp h.symm hu,u,hu,.inl rfl⟩

omit [DecidableEq V] in
theorem reach_step {u v : V} (hu : u ∈ Reach G Z S) (hv : v ∉ Z) (he : G u v) :
    v ∈ Reach G Z S := by
  obtain ⟨huz,w,hw,hp⟩ := mem_Reach.mp hu
  refine mem_Reach.mpr ⟨hv,w,hw,.inr ?_⟩
  rcases hp with rfl | hp
  · exact .single ⟨huz,he,hv⟩
  · exact .tail hp ⟨huz,he,hv⟩

theorem boundary_reach : boundary G (Reach G Z S) ⊆ Z := by
  intro v hv
  obtain ⟨hn,u,hu,he⟩ := (mem_boundary G).mp hv
  by_contra hh
  exact hn (reach_step hu hh he)

theorem reach_internal : Internal G S (Reach G Z S) := by
  intro X hs hn
  by_contra h
  apply hn
  intro v hv
  obtain ⟨hdel,u,hu,hp⟩ := mem_Reach.mp hv
  clear hdel hv
  rcases hp with rfl | hp
  · exact hs hu
  induction hp with
  | single e =>
    by_contra hv
    have h1 : u ∈ Reach G Z S := mem_Reach.mpr ⟨e.1,u,hu,.inl rfl⟩
    exact h ⟨u,mem_inter.mpr ⟨h1,hs hu⟩,_,reach_step h1 e.2.2 e.2.1,hv,e.2.1⟩
  | @tail a b q e ih =>
    by_contra hv
    have h1 : a ∈ Reach G Z S := mem_Reach.mpr ⟨e.1,u,hu,.inr q⟩
    exact h ⟨a,mem_inter.mpr ⟨h1,ih⟩,b,reach_step h1 e.2.2 e.2.1,hv,e.2.1⟩

theorem boundary_disjoint : Disjoint (boundary G A) A := by
  rw [disjoint_left]
  exact fun _ h => ((mem_boundary G).mp h).1

theorem reach_projection (hs : S ⊆ A) : Reach G (boundary G A) S ⊆ A := by
  intro v hv
  obtain ⟨hdel,u,hu,hp⟩ := mem_Reach.mp hv
  clear hdel hv
  rcases hp with rfl | hp
  · exact hs hu
  induction hp with
  | single e =>
    by_contra hn
    exact e.2.2 ((mem_boundary G).mpr ⟨hn,u,hs hu,e.2.1⟩)
  | @tail a b _ e ih =>
    by_contra hn
    exact e.2.2 ((mem_boundary G).mpr ⟨hn,a,ih,e.2.1⟩)

theorem internal_projection (h : Internal G S R) (hs : S ⊆ A) (hr : R ⊆ A) :
    R ⊆ Reach G (boundary G A) S := by
  by_contra hn
  have hd : Disjoint (boundary G A) S := boundary_disjoint.mono_right hs
  obtain ⟨u,hu,v,hv,hv',hg⟩ := h _ (src_reach hd) hn
  exact hv' (reach_step (mem_inter.mp hu).2 (disjoint_left.mp boundary_disjoint.symm (hr hv)) hg)

theorem price_projection (hs : S ⊆ A) :
    price G T (Reach G (boundary G A) S) ≤ price G T A := by
  rw [price_eq,price_eq]
  exact Nat.add_le_add (card_le_card boundary_reach)
    (card_le_card (inter_subset_inter (Subset.refl _) (reach_projection hs)))

omit [DecidableEq V] in
theorem legal_reach (hs : S ⊆ W) (hz : Disjoint Z W) : Legal G W S ∅ (Reach G Z S) := by
  refine ⟨src_reach (hz.mono_right hs),?_,by simp⟩
  exact fun _ hu _ hv hg => reach_step hu (disjoint_left.mp hz.symm hv) hg

private theorem to_front {u v : V} (hu : u ∈ Reach (residual G C) Z S)
    (hv : v ∉ Z) (he : residual G C u v) : v ∈ front G C S Z := by
  obtain ⟨huz,w,hw,hp⟩ := mem_Reach.mp hu
  refine mem_front.mpr ⟨w,hw,pos_residual.mp ?_⟩
  rcases hp with rfl | hp
  · exact .single ⟨huz,he,hv⟩
  · exact .tail hp ⟨huz,he,hv⟩

private theorem from_front {v : V} (hv : v ∈ front G C S Z) :
    ∃ u ∈ Reach (residual G C) Z S, residual G C u v := by
  obtain ⟨w,hw,hp⟩ := mem_front.mp hv
  have p := pos_residual.mpr hp
  cases p with
  | single e => exact ⟨w,mem_Reach.mpr ⟨e.1,w,hw,.inl rfl⟩,e.2.1⟩
  | @tail a _ q e => exact ⟨a,mem_Reach.mpr ⟨e.1,w,hw,.inr q⟩,e.2.1⟩

private theorem front_subset : front G C S Z ⊆ Reach (residual G C) Z S := by
  intro v hv
  obtain ⟨u,hu,hp⟩ := mem_front.mp hv
  exact mem_Reach.mpr ⟨(pos_residual.mpr hp).right,u,hu,.inr (pos_residual.mpr hp)⟩

private theorem legal_front (hs : S ⊆ W) (hu : U ⊆ W) (hz : Sep G W C S U Z) :
    Legal (residual G C) W S U (Reach (residual G C) Z S) := by
  have hzw : Disjoint Z W := hz.1.mono_right subset_union_left
  have h := legal_reach (G := residual G C) hs hzw
  refine ⟨h.1,h.2.1,?_⟩
  intro u h1 v h2 hg
  exact disjoint_left.mp hz.2 (to_front h1 (disjoint_left.mp hzw.symm (hu h2)) hg) h2

theorem boundary_sep (ha : Legal (residual G C) W S U A) :
    Sep G W C S U (boundary (residual G C) A) := by
  constructor
  · rw [disjoint_left]
    intro v hv h
    obtain ⟨hn,u,hu,hg⟩ := (mem_boundary _).mp hv
    exact (mem_union.mp h).elim (fun hw => hn (ha.2.1 u hu v hw hg)) hg.2.2
  · rw [disjoint_left]
    intro v hv h
    obtain ⟨u,hu,hg⟩ := from_front hv
    exact ha.2.2 u (reach_projection ha.1 hu) v h hg

theorem important_boundary (hs : S ⊆ W) (hu : U ⊆ W)
    (hz : Important G W C S U Z) :
    Z = boundary (residual G C) (Reach (residual G C) Z S) :=
  Subset.antisymm (hz.2.1 _ (boundary_sep (legal_front hs hu hz.1)) boundary_reach)
    boundary_reach

theorem realized_of_cover {F : Finset (Finset V)}
    (cov : Cover (residual G C) S ∅ p (Legal (residual G C) W S U) F)
    (hs : S ⊆ W) (hu : U ⊆ W)
    (hz : Important G W C S U Z) (hp : Z.card ≤ p) :
    Z ∈ F.image (boundary (residual G C)) := by
  let H := residual G C
  let R := Reach H Z S
  have hr : Legal H W S U R := legal_front hs hu hz.1
  have eq : price H ∅ R = Z.card := by
    rw [price_eq]
    have he : Z = boundary H R := important_boundary hs hu hz
    simp [← he]
  obtain ⟨Y,hY,hrY,hq⟩ := cov.2 R hr (eq.le.trans hp) R (Subset.refl _) reach_internal
  have hy : Legal H W S U Y := (cov.1 Y hY).1
  have hsep := boundary_sep hy
  have hcard : (boundary H Y).card ≤ Z.card := by
    rw [price_eq] at hq
    simpa using hq.trans eq.le
  have hr' := internal_projection (G := H) (S := S) reach_internal hy.1 hrY
  have hle : front G C S Z ⊆ front G C S (boundary H Y) := by
    intro v hv
    obtain ⟨u,hu',hg⟩ := from_front hv
    exact to_front (hr' hu') (disjoint_left.mp boundary_disjoint.symm (hrY (front_subset hv))) hg
  have hge := hz.2.2 _ hsep hcard hle
  have hsub : Z ⊆ boundary H Y := by
    intro v hv
    have hv' := (important_boundary hs hu hz).le hv
    obtain ⟨_,u,hu',hg⟩ := (mem_boundary _).mp hv'
    by_contra hn
    have h := hge (to_front (hr' hu') hn hg)
    exact (mem_Reach.mp (front_subset h)).1 hv
  exact mem_image.mpr ⟨Y,hY,(eq_of_subset_of_card_le hsub hcard).symm⟩

theorem realized (hs : S ⊆ W) (hu : U ⊆ W)
    (hz : Important G W C S U Z) (hp : Z.card ≤ p) :
    Z ∈ (sides (residual G C) W S ∅ U p).image (boundary (residual G C)) :=
  realized_of_cover sides_cover hs hu hz hp

/-- All important separators of size at most p occur in this pool of
at most 4^p sets. Every pool element is itself a separator. -/
noncomputable def pool (G : V → V → Prop) (W C S U : Finset V) (p : ℕ) :=
  (sides (residual G C) W S ∅ U p).image (boundary (residual G C))

theorem pool_card : (pool G W C S U p).card ≤ 4^p :=
  card_image_le.trans sides_card

theorem pool_sep (hz : Z ∈ pool G W C S U p) : Sep G W C S U Z := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hz
  exact boundary_sep (sides_cover.1 A ha).1

/-- A separator with the same region as an important one contains its
entire boundary. -/
private theorem important_tie {Q : Finset V} (hs : S ⊆ W) (hu : U ⊆ W)
    (hz : Important G W C S U Z) (hq : Sep G W C S U Q)
    (hle : front G C S Z ⊆ front G C S Q) (hge : front G C S Q ⊆ front G C S Z) :
    Z ⊆ Q := by
  intro v hv
  have hv' := (important_boundary hs hu hz).le hv
  obtain ⟨_,u,hu',hg⟩ := (mem_boundary _).mp hv'
  have hr : u ∈ Reach (residual G C) Q S := by
    obtain ⟨_,w,hw,hp⟩ := mem_Reach.mp hu'
    rcases hp with rfl | hp
    · exact src_reach (hq.1.mono_right (hs.trans subset_union_left)) hw
    · exact front_subset (hle (mem_front.mpr ⟨w,hw,pos_residual.mp hp⟩))
  by_contra hn
  exact (mem_Reach.mp (front_subset (hge (to_front hr hn hg)))).1 hv

/-- A bounded pool suffices for both minimality and the farthest-region
test. A counterexample outside it has an important dominator inside it. -/
noncomputable def smallFilter (G : V → V → Prop) (W C S U : Finset V) (p : ℕ) :
    Finset (Finset V) :=
  let F := pool G W C S U p
  F.filter fun Z => Z.card = p ∧ ∀ Q ∈ F, Q.card ≤ p → front G C S Z ⊆ front G C S Q →
    front G C S Q ⊆ front G C S Z ∧ Z ⊆ Q

theorem smallFilter_spec (hs : S ⊆ W) (hu : U ⊆ W) :
    Z ∈ smallFilter G W C S U p ↔ Important G W C S U Z ∧ Z.card = p := by
  constructor
  · intro h
    obtain ⟨hZ,hz,ht⟩ := mem_filter.mp h
    refine ⟨⟨pool_sep hZ,?_,?_⟩,hz⟩
    · intro Q hq hsub
      obtain ⟨Y,hy,hyq,hf⟩ := dominates hq
      have hb := hyq.trans ((card_le_card hsub).trans hz.le)
      have hzy := (ht Y (realized hs hu hy hb) hb ((front_anti G C S hsub).trans hf)).2
      exact (eq_of_subset_of_card_le hsub ((card_le_card hzy).trans hyq)).ge
    · intro Q hq hcard hle
      obtain ⟨Y,hy,hyq,hf⟩ := dominates hq
      have hb := hyq.trans (hcard.trans hz.le)
      exact hf.trans (ht Y (realized hs hu hy hb) hb (hle.trans hf)).1
  · rintro ⟨hz,hp⟩
    refine mem_filter.mpr ⟨realized hs hu hz hp.le,hp,?_⟩
    intro Q hq hcard hle
    have hsep := pool_sep hq
    have hge := hz.2.2 Q hsep (hcard.trans hp.ge) hle
    exact ⟨hge,important_tie hs hu hz hsep hle hge⟩

end Cut

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop}
  {W C L U Z : Finset V} {z : ℕ}

noncomputable def separators (G : V → V → Prop) (W C L U : Finset V) (z : ℕ) :
    Finset (Finset V) := by
  classical
  exact if L ⊆ W ∧ U ⊆ W then Cut.smallFilter G W C L U z
    else univ.filter fun Z => Important G W C L U Z ∧ Z.card = z

@[simp] theorem mem_separators :
    Z ∈ separators G W C L U z ↔ Important G W C L U Z ∧ Z.card = z := by
  classical
  unfold separators
  split
  next h => exact Cut.smallFilter_spec h.1 h.2
  next => simp

/-- Proposition 4, allowing all sizes up to the budget at once. -/
theorem important_count (hL : L ⊆ W) (hU : U ⊆ W)
    (F : Finset (Finset V)) (h : ∀ Z ∈ F, Important G W C L U Z ∧ Z.card ≤ z) :
    F.card ≤ 4^z := by
  have hsub : F ⊆ (Cut.sides (Cut.residual G C) W L ∅ U z).image
      (Cut.boundary (Cut.residual G C)) :=
    fun Z hz => Cut.realized hL hU (h Z hz).1 (h Z hz).2
  exact (card_le_card hsub).trans (card_image_le.trans Cut.sides_card)

theorem card_separators (hL : L ⊆ W) (hU : U ⊆ W) :
    (separators G W C L U z).card ≤ 4^z :=
  important_count hL hU _ (fun _ hz =>
    ⟨(mem_separators.mp hz).1,(mem_separators.mp hz).2.le⟩)

end DFVS
