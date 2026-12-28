import DFVS.ReachScan
import DFVS.Candidate
import DFVS.Network

/-!
# Bounded implementations of the two separator filters

The mathematical specifications quantify over all competitors. The
equalities below replace both global tests by pairwise comparisons inside a
single output of the minimum-cut search. This also removes any need to test
internal reachability or minimality by exhaustive subset search.
-/

namespace DFVS
open Finset Cut
variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop}
  {W C L S T U R Z : Finset V} {p z : ℕ}

namespace Cut

noncomputable def projectedSides (G : V → V → Prop) (W S T : Finset V) (p : ℕ) :=
  (sides G W S T ∅ p).image fun Y => Reach G (boundary G Y) S

theorem projectedSides_card : (projectedSides G W S T p).card ≤ 4^p :=
  card_image_le.trans sides_card

theorem projectedSides_spec (hr : R ∈ projectedSides G W S T p) :
    Feasible G W S R ∧ price G T R ≤ p := by
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hr
  obtain ⟨hl,hp⟩ := sides_cover.1 Y hy
  exact ⟨projected hl,(price_projection hl.1).trans hp⟩

theorem projectedSides_cover (hr : Feasible G W S R) (hp : price G T R ≤ p) :
    ∃ Y ∈ projectedSides G W S T p, R ⊆ Y ∧ price G T Y ≤ price G T R := by
  obtain ⟨Y,hY,hry,hcost⟩ := sides_cover.2 R hr.1 hp R (Subset.refl _) hr.2
  have hy : Legal G W S ∅ Y := (sides_cover.1 Y hY).1
  exact ⟨_,mem_image_of_mem _ hY,internal_projection hr.2 hy.1 hry,
    (price_projection hy.1).trans hcost⟩

open scoped Classical in
theorem gateSides_eq_filter :
    gateSides G W S T p = (projectedSides G W S T p).filter fun R =>
      ∀ Y ∈ projectedSides G W S T p, R ⊆ Y → price G T Y ≤ price G T R → Y ⊆ R := by
  ext R
  rw [mem_gateSides,mem_filter]
  constructor
  · rintro ⟨hr,hp,hm⟩
    obtain ⟨Y,hy,hry,hcy⟩ := projectedSides_cover hr hp
    have eq := Subset.antisymm hry (hm Y (projectedSides_spec hy).1 hry hcy)
    exact ⟨eq.symm ▸ hy,fun X hx => hm X (projectedSides_spec hx).1⟩
  · rintro ⟨hr,hm⟩
    obtain ⟨hl,hp⟩ := projectedSides_spec hr
    refine ⟨hl,hp,?_⟩
    intro X hx hrx hcx
    obtain ⟨Y,hy,hxy,hcy⟩ := projectedSides_cover hx (hcx.trans hp)
    exact hxy.trans (hm Y hy (hrx.trans hxy) (hcy.trans hcx))

/-- The search used by the two measured filters. -/
noncomputable def activeSides (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :=
  search (Net.flowQuery G W S T U p) (boundary G) firstVertex (2*p) ∅ ∅

theorem activeSides_eq : activeSides G W S T U p = smallSides G W S T U p :=
  Net.search_eq

noncomputable def seen (G : V → V → Prop) (X S : Finset V) :=
  (Scan.run (Scan.lists G) X S.toList).seen

theorem seen_eq (X : Finset V) : seen G X S = Reach G X S :=
  ((Scan.lists_represents G).reach X S).1

/-- Use the same residual graph as the side search, including when
initializing the search at the successors of the sources. -/
noncomputable def aheadRun (G : V → V → Prop) (C S Z : Finset V) :=
  Scan.positive (Scan.lists (residual G C)) Z S.toList

noncomputable def ahead (G : V → V → Prop) (C S Z : Finset V) :=
  (aheadRun G C S Z).seen

theorem ahead_eq : ahead G C S Z = front G C S Z := by
  have he := ((Scan.lists_represents (residual G C)).front ∅ S Z).1
  simp only [empty_union] at he
  rw [ahead,aheadRun,he]
  ext v
  simp only [mem_front,empty_union,pos_residual]

theorem ahead_visits (G : V → V → Prop) (C S : Finset V) (F : Finset (Finset V)) :
    ∑ Z ∈ F, ((aheadRun G C S Z).setup + (aheadRun G C S Z).scans) ≤
      2 * F.card * (Fintype.card V + Compression.arcCount (residual G C)) := by
  let N := Fintype.card V + Compression.arcCount (residual G C)
  refine le_trans (b := ∑ _Z ∈ F, 2*N) ?_ ?_
  case refine_2 => rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm 2 F.card,mul_assoc]
  apply sum_le_sum
  intro Z _
  have h := ((Scan.lists_represents (residual G C)).front ∅ S Z).2
  simp only [empty_union] at h
  unfold aheadRun
  rw [two_mul]
  exact Nat.add_le_add h.2 h.1

/-- Only the bounded family is compared. This equality also holds on
malformed tickets, where the source or target may not be protected. -/
noncomputable def filterBoundaries (G : V → V → Prop) (C S : Finset V) (p : ℕ)
    (family : Finset (Finset V)) :=
  let F := family.image (boundary (residual G C))
  let rows := F.toList.map fun Z => (Z, ahead G C S Z)
  ((rows.filter fun z => decide (z.1.card = p) && rows.all fun q =>
    decide (q.1.card ≤ p → z.2 ⊆ q.2 → q.2 ⊆ z.2 ∧ z.1 ⊆ q.1)).map Prod.fst).toFinset

noncomputable def activeFilter (G : V → V → Prop) (W C S U : Finset V) (p : ℕ) :=
  filterBoundaries G C S p (activeSides (residual G C) W S ∅ U p).family

theorem activeFilter_eq : activeFilter G W C S U p = smallFilter G W C S U p := by
  ext Z
  simp only [activeFilter,filterBoundaries,smallFilter,pool,sides,activeSides_eq,List.mem_toFinset,List.mem_map,
    List.mem_filter,List.all_eq_true,mem_toList,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨⟨R,hr,rfl⟩,hc,h⟩,rfl⟩
    exact mem_filter.mpr ⟨hr,hc,fun Q hQ => by simpa only [ahead_eq] using h (Q,ahead G C S Q) ⟨Q,hQ,rfl⟩⟩
  · intro hz0
    obtain ⟨hz,hc,h⟩ := mem_filter.mp hz0
    refine ⟨(Z,ahead G C S Z),⟨⟨Z,hz,rfl⟩,hc,?_⟩,rfl⟩
    rintro _ ⟨Q,hQ,rfl⟩
    simpa only [ahead_eq] using h Q hQ

/-- The bounded search explicitly calls the split-network flow solver.
Its call counter is the one used to charge candidate enumeration. -/
noncomputable def flowSides (G : V → V → Prop) (W S T : Finset V) (p : ℕ) :=
  search (Net.flowQuery G W S T ∅ p) (boundary G) firstVertex (2*p) ∅ ∅

theorem flowSides_eq : flowSides G W S T p = smallSides G W S T ∅ p :=
  Net.search_eq

theorem flowSides_cost :
    Net.pathSearches G W S T ∅ p (2*p) ∅ ∅ ≤ (flowSides G W S T p).calls * (p+1) :=
  Net.pathSearches_le _

/-- Project each of the at most 4^p sides onto reachable vertices, then
compare these projections only with one another. -/
noncomputable def filterGates (G : V → V → Prop) (S T : Finset V)
    (family : Finset (Finset V)) :=
  let F := family.image fun Y => seen G (boundary G Y) S
  F.filter fun R => F.toList.all fun Y => decide (R ⊆ Y → price G T Y ≤ price G T R → Y ⊆ R)

noncomputable def flowGateSides (G : V → V → Prop) (W S T : Finset V) (p : ℕ) :=
  filterGates G S T (flowSides G W S T p).family

theorem flowGateSides_eq : flowGateSides G W S T p = gateSides G W S T p := by
  rw [gateSides_eq_filter]
  ext Z
  simp only [flowGateSides,filterGates,mem_filter,List.all_eq_true,mem_toList,decide_eq_true_eq]
  simp only [flowSides_eq,seen_eq,projectedSides,sides]

theorem flowGateSides_card : (flowGateSides G W S T p).card ≤ 4^p := by
  rw [flowGateSides_eq]
  exact gateSides_card

noncomputable def cutPool (G : V → V → Prop) (W C L U : Finset V) (z : ℕ) :=
  (sides (residual G C) W L ∅ U z).image (boundary (residual G C))

theorem cutPool_card : (cutPool G W C L U z).card ≤ 4^z :=
  card_image_le.trans sides_card

theorem cutPool_sep (hz : Z ∈ cutPool G W C L U z) : Sep G W C L U Z := by
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
  exact boundary_sep (sides_cover.1 _ hy).1

private theorem region_eq (hl : L ⊆ W) (hz : Sep G W C L U Z) :
    Reach (residual G C) Z L = L ∪ front G C L Z := by
  apply Subset.antisymm
  · intro v hv
    obtain ⟨_,u,hu,hp⟩ := mem_Reach.mp hv
    rcases hp with rfl | hp
    · exact mem_union_left _ hu
    exact mem_union_right _ (mem_front.mpr ⟨u,hu,pos_residual.mp hp⟩)
  · refine union_subset (src_reach (hz.1.mono_right (hl.trans subset_union_left))) ?_
    intro v hv
    obtain ⟨u,hu,hp⟩ := mem_front.mp hv
    have h := pos_residual.mpr hp
    exact mem_Reach.mpr ⟨h.right,u,hu,.inr h⟩

private theorem unique_dominator {Q : Finset V} (hl : L ⊆ W) (hu : U ⊆ W)
    (hz : Important G W C L U Z) (hq : Sep G W C L U Q) (hc : Q.card ≤ Z.card)
    (hr : front G C L Z ⊆ front G C L Q) : Q = Z := by
  have he : Reach (residual G C) Z L = Reach (residual G C) Q L := by
    rw [region_eq hl hz.1,region_eq hl hq,Subset.antisymm hr (hz.2.2 Q hq hc hr)]
  have hsub : Z ⊆ Q := by
    rw [important_boundary hl hu hz,he]
    exact boundary_reach
  exact (eq_of_subset_of_card_le hsub hc).symm

end Cut

/-- Lemma 8 through the bounded flow search. The zero-size case needs
neither a search nor a projection. -/
noncomputable def fastCandidate (G : V → V → Prop) (W C S T : Finset V) (d s : ℕ) :
    Finset (Finset V) :=
  if s = 0 then {∅} else
    (flowGateSides (residual G C) W (S \ C) T (d+s)).biUnion
      fun R => (R ∩ T).powersetCard s

theorem fastCandidate_eq {d s : ℕ} :
    fastCandidate G W C S T d s = candidate G W C S T d s := by
  rw [fastCandidate, candidate, flowGateSides_eq]

open scoped Classical in
theorem separators_eq_filter (hl : L ⊆ W) (hu : U ⊆ W) :
    separators G W C L U z = (cutPool G W C L U z).filter fun Z =>
      Z.card = z ∧ ∀ Q ∈ cutPool G W C L U z,
        Q.card ≤ Z.card → front G C L Z ⊆ front G C L Q → Q = Z := by
  ext Z
  rw [mem_separators,mem_filter]
  constructor
  · rintro ⟨hz,hc⟩
    exact ⟨realized hl hu hz hc.le,hc,fun Q hq => unique_dominator hl hu hz (cutPool_sep hq)⟩
  · rintro ⟨hz,hc,hf⟩
    have inv (Q : Finset V) (hq : Sep G W C L U Q) (hle : Q.card ≤ Z.card)
        (hr : front G C L Z ⊆ front G C L Q) :
        Z.card ≤ Q.card ∧ front G C L Q ⊆ front G C L Z := by
      obtain ⟨R,hR,hcR,hrR⟩ := dominates hq
      have hmem := realized hl hu hR ((hcR.trans hle).trans hc.le)
      have eq := hf R hmem (hcR.trans hle) (hr.trans hrR)
      subst R
      exact ⟨hcR,hrR⟩
    refine ⟨⟨cutPool_sep hz,?_,fun Q hq hle hr => (inv Q hq hle hr).2⟩,hc⟩
    intro Q hq hsub
    have hle := (inv Q hq (card_le_card hsub) (front_anti G C L hsub)).1
    exact (eq_of_subset_of_card_le hsub hle).ge

end DFVS
