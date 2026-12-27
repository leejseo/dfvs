import DFVS.MinCutTree

/-!
# A median pair of minimum source sides

With a vertex v split into source and sink, the legal sides are closed under
intersection and union. Uncrossing a minimum cut into the gap between two
consecutive minimum sides preserves its boundary if that boundary lies
entirely in the gap and avoids both end cuts. This is impossible for a
positive minimum value.
-/

namespace DFVS.Median
open Finset Cut
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : V → V → Prop} {W A R Y : Finset V} {v : V} {μ : ℕ} {mass : Finset V → ℕ}

def Optimal (G : V → V → Prop) (W : Finset V) (v : V) (μ : ℕ) (A : Finset V) : Prop :=
  Legal G W {v} {v} A ∧ (boundary G A).card = μ

/-- At either end of the chain, the missing side is replaced by ∅ or univ. -/
structure Junction (G : V → V → Prop) (W : Finset V) (v : V) (μ : ℕ)
    (mass : Finset V → ℕ) (R Y : Finset V) : Prop where
  sub : R ⊆ Y
  light : R = ∅ ∨ Optimal G W v μ R ∧ 2 * mass R ≤ mass univ
  heavy : Y = univ ∨ Optimal G W v μ Y ∧ mass univ < 2 * mass Y
  adjacent : ∀ X, Optimal G W v μ X → R ⊆ X → X ⊆ Y → X = R ∨ X = Y

theorem uncross
    (hmin : ∀ X, Legal G W {v} {v} X → μ ≤ (boundary G X).card)
    (ha : Optimal G W v μ A) (hy : Optimal G W v μ Y) :
    Optimal G W v μ (A ∪ Y) ∧ Optimal G W v μ (A ∩ Y) := by
  have hj : Legal G W {v} {v} (A ∪ Y) := by
    refine ⟨ha.1.1.trans subset_union_left,?_,?_⟩
    · intro u hu w hw he
      exact mem_union.mpr ((mem_union.mp hu).imp (fun h => ha.1.2.1 u h w hw he)
        (fun h => hy.1.2.1 u h w hw he))
    · intro u hu w hw he
      exact (mem_union.mp hu).elim (fun h => ha.1.2.2 u h w hw he)
        (fun h => hy.1.2.2 u h w hw he)
  have hi : Legal G W {v} {v} (A ∩ Y) := by
    refine ⟨subset_inter ha.1.1 hy.1.1,?_,fun u hu => ha.1.2.2 u (mem_inter.mp hu).1⟩
    intro u hu w hw he
    exact mem_inter.mpr ⟨ha.1.2.1 u (mem_inter.mp hu).1 w hw he,
      hy.1.2.1 u (mem_inter.mp hu).2 w hw he⟩
  have hc := submodular G univ ∅ A Y
  simp only [cost,univ_inter,empty_inter,card_empty,Nat.add_zero,ha.2,hy.2] at hc
  have hl := hmin _ hj
  have hr := hmin _ hi
  exact ⟨⟨hj,by omega⟩,⟨hi,by omega⟩⟩

/-- Moving the lower endpoint up to R preserves all boundary vertices
because they are outside R. The equality of cardinalities gives the reverse
inclusion. -/
private theorem raise_lower
    (hmin : ∀ X, Legal G W {v} {v} X → μ ≤ (boundary G X).card)
    (ha : Optimal G W v μ A) (hr : R = ∅ ∨ Optimal G W v μ R)
    (hout : ∀ x ∈ boundary G A, x ∉ R) :
    Optimal G W v μ (A ∪ R) ∧ boundary G (A ∪ R) = boundary G A := by
  rcases hr with rfl|hr
  · rw [union_empty]
    exact ⟨ha,rfl⟩
  have hj := (uncross hmin ha hr).1
  refine ⟨hj,(eq_of_subset_of_card_le ?_ (hj.2.trans ha.2.symm).le).symm⟩
  intro x hx
  obtain ⟨hn,u,hu,he⟩ := (mem_boundary G).mp hx
  exact (mem_boundary G).mpr ⟨fun h => (mem_union.mp h).elim hn (hout x hx),
    u,mem_union_left _ hu,he⟩

/-- If the boundary lies inside Y, then the union has the same boundary
as Y. Any new boundary vertex of the intersection would belong to that
union and simultaneously be outside it. -/
private theorem lower_upper
    (hmin : ∀ X, Legal G W {v} {v} X → μ ≤ (boundary G X).card)
    (ha : Optimal G W v μ A) (hy : Y = univ ∨ Optimal G W v μ Y)
    (hin : boundary G A ⊆ Y) :
    Optimal G W v μ (A ∩ Y) ∧ boundary G (A ∩ Y) = boundary G A := by
  rcases hy with rfl|hy
  · rw [inter_univ]
    exact ⟨ha,rfl⟩
  obtain ⟨hj,hi⟩ := uncross hmin ha hy
  have heq : boundary G (A ∪ Y) = boundary G Y := by
    apply eq_of_subset_of_card_le _ (hy.2.trans hj.2.symm).le
    intro x hx
    obtain ⟨hn,u,hu,he⟩ := (mem_boundary G).mp hx
    have hnY : x ∉ Y := fun h => hn (mem_union_right _ h)
    rcases mem_union.mp hu with hu|hu
    · exact False.elim (hnY (hin ((mem_boundary G).mpr
        ⟨fun h => hn (mem_union_left _ h),u,hu,he⟩)))
    · exact (mem_boundary G).mpr ⟨hnY,u,hu,he⟩
  refine ⟨hi,eq_of_subset_of_card_le ?_ (ha.2.trans hi.2.symm).le⟩
  intro x hx
  obtain ⟨hn,u,hu,he⟩ := (mem_boundary G).mp hx
  obtain ⟨hua,huy⟩ := mem_inter.mp hu
  refine (mem_boundary G).mpr ⟨?_,u,hua,he⟩
  intro hxA
  have hb : x ∈ boundary G Y :=
    (mem_boundary G).mpr ⟨fun h => hn (mem_inter.mpr ⟨hxA,h⟩),u,huy,he⟩
  rw [← heq] at hb
  exact ((mem_boundary G).mp hb).1 (mem_union_left _ hxA)

/-- The two endpoint cuts cost at most twice the minimum value.
No minimum boundary can lie entirely between them. This proof depends
only on adjacency, so the junction may come from a residual search. -/
theorem Junction.bounds (h : Junction G W v μ mass R Y) (hpos : 0 < μ)
    (hmin : ∀ X, Legal G W {v} {v} X → μ ≤ (boundary G X).card) :
    (boundary G R ∪ boundary G Y).card ≤ 2*μ ∧
      ∀ A, Optimal G W v μ A → ¬ boundary G A ⊆ (Y \ R) \ (boundary G R ∪ boundary G Y) := by
  constructor
  · have hR : (boundary G R).card ≤ μ := by
      rcases h.light with rfl|hr
      · have he : boundary G ∅ = ∅ := by ext; simp
        simp [he]
      · exact hr.1.2.le
    have hY : (boundary G Y).card ≤ μ := by
      rcases h.heavy with rfl|hy
      · have he : boundary G univ = ∅ := by ext; simp
        simp [he]
      · exact hy.1.2.le
    exact (card_union_le _ _).trans (by omega)
  intro A ha hsub
  have inner : boundary G A ⊆ Y \ R := hsub.trans sdiff_subset
  obtain ⟨hj,ej⟩ := raise_lower hmin ha (h.light.imp_right And.left)
    (fun _ hx => (mem_sdiff.mp (inner hx)).2)
  obtain ⟨hi,ei⟩ := lower_upper hmin hj (h.heavy.imp_right And.left)
    (by rw [ej]; exact inner.trans sdiff_subset)
  have he := ei.trans ej
  have hel := h.adjacent _ hi (subset_inter subset_union_right h.sub) inter_subset_right
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (boundary G A).card by rw [ha.2]; exact hpos)
  apply (mem_sdiff.mp (hsub hx)).2
  rcases hel with hr|hy
  · rw [hr] at he
    exact mem_union_left _ (he.symm ▸ hx)
  · rw [hy] at he
    exact mem_union_right _ (he.symm ▸ hx)

omit [DecidableEq V] in
private theorem least_card (P : Finset V → Prop) (hex : ∃ X, P X) :
    ∃ Y, P Y ∧ ∀ X, P X → X ⊆ Y → X = Y := by
  classical
  obtain ⟨X,hx⟩ := hex
  obtain ⟨Y,hy,hl⟩ := (univ.filter P).exists_min_image card
    ⟨X,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  exact ⟨Y,(mem_filter.mp hy).2,fun X hp hs =>
    eq_of_subset_of_card_le hs (hl X (mem_filter.mpr ⟨mem_univ _,hp⟩))⟩

omit [DecidableEq V] in
private theorem greatest_card (P : Finset V → Prop) (hex : ∃ X, P X) :
    ∃ R, P R ∧ ∀ X, P X → R ⊆ X → X = R := by
  classical
  obtain ⟨X,hx⟩ := hex
  obtain ⟨R,hr,hl⟩ := (univ.filter P).exists_max_image card
    ⟨X,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  exact ⟨R,(mem_filter.mp hr).2,fun X hp hs =>
    (eq_of_subset_of_card_le hs (hl X (mem_filter.mpr ⟨mem_univ _,hp⟩))).symm⟩

/-- A finite extremal argument for selecting the two sides. -/
theorem junction_exists (G : V → V → Prop) (W : Finset V) (v : V) (μ : ℕ)
    (mass : Finset V → ℕ) (hex : ∃ X, Optimal G W v μ X) :
    ∃ R Y, Junction G W v μ mass R Y := by
  by_cases hlight : ∃ X, Optimal G W v μ X ∧ 2 * mass X ≤ mass univ
  · obtain ⟨R,hr,hmax⟩ := greatest_card _ hlight
    by_cases hnext : ∃ X, Optimal G W v μ X ∧ R ⊆ X ∧ X ≠ R
    · obtain ⟨Y,hy,hmin⟩ := least_card _ hnext
      have hh : mass univ < 2 * mass Y :=
        lt_of_not_ge fun hl => hy.2.2 (hmax Y ⟨hy.1,hl⟩ hy.2.1)
      refine ⟨R,Y,hy.2.1,.inr hr,.inr ⟨hy.1,hh⟩,?_⟩
      intro X hx hrx hxy
      exact or_iff_not_imp_left.mpr fun hn => hmin X ⟨hx,hrx,hn⟩ hxy
    · refine ⟨R,univ,subset_univ _,.inr hr,.inl rfl,?_⟩
      intro X hx hrx _
      exact .inl (by_contra fun hn => hnext ⟨X,hx,hrx,hn⟩)
  · obtain ⟨Y,hy,hmin⟩ := least_card _ hex
    have hh : mass univ < 2 * mass Y := lt_of_not_ge fun hl => hlight ⟨Y,hy,hl⟩
    exact ⟨∅,Y,empty_subset _,.inl rfl,.inr ⟨hy,hh⟩,
      fun X hx _ hs => .inr (hmin X hx hs)⟩

theorem median (G : V → V → Prop) (W : Finset V) (v : V) (μ : ℕ)
    (mass : Finset V → ℕ) (_hm : Monotone mass) (hpos : 0 < μ)
    (hex : ∃ A, Optimal G W v μ A)
    (hmin : ∀ A, Legal G W {v} {v} A → μ ≤ (boundary G A).card) :
    ∃ R Y : Finset V, R ⊆ Y ∧
      (R = ∅ ∨ Optimal G W v μ R ∧ 2 * mass R ≤ mass univ) ∧
      (Y = univ ∨ Optimal G W v μ Y ∧ mass univ < 2 * mass Y) ∧
      (boundary G R ∪ boundary G Y).card ≤ 2*μ ∧
      ∀ A, Optimal G W v μ A → ¬ boundary G A ⊆ (Y \ R) \ (boundary G R ∪ boundary G Y) := by
  obtain ⟨R,Y,h⟩ := junction_exists G W v μ mass hex
  exact ⟨R,Y,h.sub,h.light,h.heavy,h.bounds hpos hmin⟩

end DFVS.Median
