import DFVS.Basic
import DFVS.Boundary
import Mathlib.Data.Fintype.EquivFin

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

/-- The source side contains S, is closed under protected successor edges,
and sends no arc into forbidden destinations. -/
def Legal (G : V → V → Prop) (W S U A : Finset V) : Prop :=
  S ⊆ A ∧ (∀ u ∈ A, ∀ v ∈ W, G u v → v ∈ A) ∧ (∀ u ∈ A, ∀ v ∈ U, ¬ G u v)

/-- Every proper prefix containing the sources has an internal outgoing edge. -/
def Internal (G : V → V → Prop) (S R : Finset V) : Prop :=
  ∀ X : Finset V, S ⊆ X → ¬ R ⊆ X → ∃ u ∈ R ∩ X, ∃ v ∈ R, v ∉ X ∧ G u v

noncomputable def price (G : V → V → Prop) (T A : Finset V) := cost G univ T A

theorem price_eq : price G T A = (boundary G A).card + (T ∩ A).card := by
  simp [price, cost]

def Cover (G : V → V → Prop) (S T : Finset V) (p : ℕ)
    (P : Finset V → Prop) (F : Finset (Finset V)) : Prop :=
  (∀ Y ∈ F, P Y ∧ price G T Y ≤ p) ∧
  ∀ X, P X → price G T X ≤ p → ∀ R, R ⊆ X → Internal G S R →
    ∃ Y ∈ F, R ⊆ Y ∧ price G T Y ≤ price G T X

/-- I must belong to the source side. D must stay outside. These are the
only changing constraints in the minimum-cut calls. -/
def Req (G : V → V → Prop) (W S U I D A : Finset V) : Prop :=
  Legal G W S U A ∧ I ⊆ A ∧ Disjoint D A

variable {I B : Finset V}

omit [Fintype V] in
private theorem Req.join (ha : Req G W S U I D A) (hb : Req G W S U I D B) :
    Req G W S U I D (A ∪ B) := by
  refine ⟨⟨ha.1.1.trans subset_union_left, ?_, ?_⟩,
    ha.2.1.trans subset_union_left, disjoint_union_right.mpr ⟨ha.2.2,hb.2.2⟩⟩
  · intro u hu v hv hg
    exact mem_union.mpr ((mem_union.mp hu).imp (fun h => ha.1.2.1 u h v hv hg)
      (fun h => hb.1.2.1 u h v hv hg))
  · intro u hu v hv hg
    exact (mem_union.mp hu).elim (fun h => ha.1.2.2 u h v hv hg)
      (fun h => hb.1.2.2 u h v hv hg)

omit [Fintype V] in
private theorem Req.meet (ha : Req G W S U I D A) (hb : Req G W S U I D B) :
    Req G W S U I D (A ∩ B) := by
  refine ⟨⟨subset_inter ha.1.1 hb.1.1, ?_, ?_⟩, subset_inter ha.2.1 hb.2.1,
    ha.2.2.mono_right inter_subset_left⟩
  · intro u hu v hv hg
    exact mem_inter.mpr ⟨ha.1.2.1 u (mem_inter.mp hu).1 v hv hg,
      hb.1.2.1 u (mem_inter.mp hu).2 v hv hg⟩
  · exact fun u hu => ha.1.2.2 u (mem_inter.mp hu).1

/-- A query returns a farthest minimum side if a legal side costs at most p.
Empty replies mean no such side exists. -/
abbrev Query (V : Type*) := Finset V → Finset V → Option (Finset V)

def QuerySpec (G : V → V → Prop) (W S T U : Finset V) (p : ℕ)
    (query : Query V) : Prop :=
  ∀ I D,
    (query I D = none → ∀ X, Req G W S U I D X → price G T X ≤ p → False) ∧
    (∀ A, query I D = some A → Req G W S U I D A ∧ price G T A ≤ p ∧
      (∀ X, Req G W S U I D X → price G T A ≤ price G T X) ∧
      (∀ X, Req G W S U I D X → A ⊂ X → price G T A < price G T X))

open scoped Classical in
/-- Finite semantics of the oracle. The union of all minimizers is itself
a minimizer by submodularity. The tree below accepts any implementation
of QuerySpec, so it need not enumerate subsets to answer each query. -/
private noncomputable def minimizers (G : V → V → Prop) (W S T U I D : Finset V)
    (p : ℕ) : Finset (Finset V) :=
  univ.filter (fun A => Req G W S U I D A ∧ price G T A ≤ p ∧
    ∀ X, Req G W S U I D X → price G T A ≤ price G T X)

private theorem mem_minimizers :
    A ∈ minimizers G W S T U I D p ↔ Req G W S U I D A ∧ price G T A ≤ p ∧
      ∀ X, Req G W S U I D X → price G T A ≤ price G T X := by
  classical
  simp [minimizers]

private theorem union_minimizers {F : Finset (Finset V)} (hf : F.Nonempty)
    (hs : F ⊆ minimizers G W S T U I D p) :
    F.biUnion id ∈ minimizers G W S T U I D p := by
  induction F using Finset.induction_on with
  | empty => simp at hf
  | @insert a F hn ih =>
    have ha := hs (mem_insert_self _ _)
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simpa using ha
    have hb := ih hF ((subset_insert _ _).trans hs)
    rw [biUnion_insert, id_eq]
    obtain ⟨ha,hp,hm⟩ := mem_minimizers.mp ha
    obtain ⟨hb,_,hmb⟩ := mem_minimizers.mp hb
    have hu : price G T (a ∪ F.biUnion id) ≤ price G T a := by
      have hsub := submodular G univ T a (F.biUnion id)
      have hlo := hmb _ (ha.meet hb)
      unfold price at *
      omega
    exact mem_minimizers.mpr ⟨ha.join hb,hu.trans hp,fun X hx => hu.trans (hm X hx)⟩

noncomputable def farQuery (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :
    Query V := fun I D =>
  let F := minimizers G W S T U I D p
  if F.Nonempty then some (F.biUnion id) else none

theorem farQuery_spec : QuerySpec G W S T U p (farQuery G W S T U p) := by
  classical
  intro I D
  let F := minimizers G W S T U I D p
  constructor
  · intro h X hx hp
    have hn : ¬ F.Nonempty := by
      intro he
      simp [farQuery,show (minimizers G W S T U I D p).Nonempty from he] at h
    let Q := univ.filter (Req G W S U I D)
    have mem {A} : A ∈ Q ↔ Req G W S U I D A := by simp [Q]
    obtain ⟨B,hb,hm⟩ := Q.exists_min_image (price G T) ⟨X,mem.mpr hx⟩
    exact hn ⟨B,mem_minimizers.mpr ⟨mem.mp hb,(hm X (mem.mpr hx)).trans hp,
      fun Y hy => hm Y (mem.mpr hy)⟩⟩
  · intro A he
    change (if F.Nonempty then some (F.biUnion id) else none) = some A at he
    split at he
    next hf =>
      cases he
      obtain ⟨ha,hp,hm⟩ := mem_minimizers.mp
        (union_minimizers hf (show F ⊆ minimizers G W S T U I D p from Subset.refl _))
      refine ⟨ha,hp,hm,?_⟩
      intro X hx hlt
      apply lt_of_le_of_ne (hm X hx)
      intro heq
      have hmem : X ∈ F :=
        mem_minimizers.mpr ⟨hx,heq.ge.trans hp,fun Y hy => heq.ge.trans (hm Y hy)⟩
      exact hlt.2 fun x h => mem_biUnion.mpr ⟨X,hmem,h⟩
    next => contradiction

/-- Fix an ordering solely to select the first undecided boundary vertex. -/
noncomputable def firstVertex (B : Finset V) : Option V :=
  let e := Fintype.equivFin V
  if h : (B.image e).Nonempty then some (e.symm ((B.image e).min' h)) else none

omit [DecidableEq V] in
theorem firstVertex_spec (B : Finset V) :
    (firstVertex B = none → B = ∅) ∧ (∀ v, firstVertex B = some v → v ∈ B) := by
  unfold firstVertex
  dsimp only
  split
  next h =>
    refine ⟨by simp,?_⟩
    intro v he
    cases he
    obtain ⟨w, hw, ew⟩ := mem_image.mp (min'_mem _ h)
    rw [← ew, Equiv.symm_apply_apply]
    exact hw
  next h =>
    simp only [image_nonempty, not_nonempty_iff_eq_empty] at h
    exact ⟨fun _ => h,by simp⟩

/-- Aggregate results and number of minimum-cut calls, including infeasible
nodes. -/
structure SearchResult (V : Type*) where
  family : Finset (Finset V)
  calls : ℕ

/-- Binary search with a bounded number of branching levels. At each node,
use the farthest minimizer A. The next side must contain A and either
contain the pivot v or keep v on its boundary. -/
def search (query : Query V) (δ : Finset V → Finset V) (pick : Finset V → Option V) :
    ℕ → Finset V → Finset V → SearchResult V
  | 0, I, D =>
    match query I D with
    | none => ⟨∅,1⟩
    | some A => ⟨{A},1⟩
  | m+1, I, D =>
    match query I D with
    | none => ⟨∅,1⟩
    | some A =>
      match pick (δ A \ D) with
      | none => ⟨{A},1⟩
      | some v =>
        let l := search query δ pick m (insert v A) D
        let r := search query δ pick m A (insert v D)
        ⟨l.family ∪ r.family, 1 + l.calls + r.calls⟩

omit [Fintype V] in
theorem search_bounds (query : Query V) (δ : Finset V → Finset V)
    (pick : Finset V → Option V) (m : ℕ) (I D : Finset V) :
    (search query δ pick m I D).family.card ≤ 2^m ∧
      (search query δ pick m I D).calls + 1 ≤ 2 * 2^m := by
  induction m generalizing I D with
  | zero =>
    cases h : query I D <;> simp [search,h]
  | succ m ih =>
    have h1 := Nat.one_le_pow m 2 (by decide)
    cases hq : query I D with
    | none => simp only [search,hq,card_empty,pow_succ]; omega
    | some A =>
      cases hp : pick (δ A \ D) with
      | none => simp only [search,hq,hp,card_singleton,pow_succ]; omega
      | some v =>
        obtain ⟨hl,hl'⟩ := ih (insert v A) D
        obtain ⟨hr,hr'⟩ := ih A (insert v D)
        simp only [search,hq,hp,pow_succ]
        exact ⟨(card_union_le _ _).trans (by omega),by omega⟩

/-- Cover correctness by the potential 2p - |D| - min price.
Inside branches raise the minimum, outside branches enlarge D. -/
theorem search_cover {query : Query V} (hq : QuerySpec G W S T U p query)
    {pick : Finset V → Option V}
    (hpick : ∀ B, (pick B = none → B = ∅) ∧ (∀ v, pick B = some v → v ∈ B))
    (m : ℕ) (hd : ∀ X, Req G W S U I D X → D ⊆ boundary G X)
    (hm : ∀ X, Req G W S U I D X → 2*p ≤ m + D.card + price G T X) :
    Cover G S T p (Req G W S U I D) (search query (boundary G) pick m I D).family := by
  induction m using Nat.strong_induction_on generalizing I D with
  | h m ih =>
    cases hres : query I D with
    | none =>
      have he : (search query (boundary G) pick m I D).family = ∅ := by
        cases m <;> simp [search,hres]
      rw [he]
      exact ⟨by simp,fun X hx hp => False.elim ((hq I D).1 hres X hx hp)⟩
    | some A =>
      obtain ⟨ha,hpa,hmin,hmax⟩ := (hq I D).2 A hres
      cases hpv : pick (boundary G A \ D) with
      | none =>
        have hb := sdiff_eq_empty_iff_subset.mp ((hpick _).1 hpv)
        have he : (search query (boundary G) pick m I D).family = {A} := by
          cases m <;> simp [search,hres,hpv]
        rw [he]
        refine ⟨fun Y hy => by simpa [mem_singleton.mp hy] using And.intro ha hpa,?_⟩
        intro Y hy _ R hr hi
        refine ⟨A,mem_singleton_self _,?_,hmin Y hy⟩
        by_contra hn
        obtain ⟨u,hu,v,hv,hv',hg⟩ := hi A ha.1.1 hn
        have hmem := hb ((mem_boundary G).mpr ⟨hv',u,(mem_inter.mp hu).2,hg⟩)
        exact disjoint_left.mp hy.2.2 hmem (hr hv)
      | some v =>
        obtain ⟨hv,hv'⟩ := mem_sdiff.mp ((hpick _).2 v hpv)
        have hlt := card_lt_card (show D ⊂ boundary G A from
          ⟨hd A ha,fun h => hv' (h hv)⟩)
        have hcost := price_eq (G := G) (T := T) (A := A)
        have hl := hm A ha
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
        have left (Y) (hy : Req G W S U (insert v A) D Y) : Req G W S U I D Y :=
          ⟨hy.1,ha.2.1.trans ((subset_insert _ _).trans hy.2.1),hy.2.2⟩
        have right (Y) (hy : Req G W S U A (insert v D) Y) : Req G W S U I D Y :=
          ⟨hy.1,ha.2.1.trans hy.2.1,(disjoint_insert_left.mp hy.2.2).2⟩
        have hi (Y) (hy : Req G W S U (insert v A) D Y) :
            2*p ≤ m + D.card + price G T Y := by
          have hgt := hmax Y (left Y hy) ⟨(subset_insert _ _).trans hy.2.1,
            fun h => ((mem_boundary G).mp hv).1 (h (hy.2.1 (mem_insert_self _ _)))⟩
          omega
        have ho (Y) (hy : Req G W S U A (insert v D) Y) :
            2*p ≤ m + (insert v D).card + price G T Y := by
          rw [card_insert_of_notMem hv']
          have hge := hmin Y (right Y hy)
          omega
        have dr (Y) (hy : Req G W S U A (insert v D) Y) : insert v D ⊆ boundary G Y := by
          obtain ⟨_,u,hu,hg⟩ := (mem_boundary G).mp hv
          exact insert_subset ((mem_boundary G).mpr
            ⟨(disjoint_insert_left.mp hy.2.2).1,u,hy.2.1 hu,hg⟩) (hd Y (right Y hy))
        obtain ⟨hI',hIi⟩ := ih m (Nat.lt_succ_self _) (fun Y h => hd Y (left Y h)) hi
        obtain ⟨hO',hOo⟩ := ih m (Nat.lt_succ_self _) dr ho
        simp only [search,hres,hpv]
        constructor
        · intro Y hy
          rcases mem_union.mp hy with h | h
          · exact ⟨left _ (hI' Y h).1,(hI' Y h).2⟩
          · exact ⟨right _ (hO' Y h).1,(hO' Y h).2⟩
        · intro Y hy hpy R hr hir
          have hsub : price G T (A ∪ Y) ≤ price G T Y := by
            have hs := submodular G univ T A Y
            have ht := hmin _ (ha.meet hy)
            unfold price at *
            omega
          have hpr := ha.join hy
          have hrr : R ⊆ A ∪ Y := hr.trans subset_union_right
          by_cases hy' : v ∈ A ∪ Y
          · obtain ⟨B,hB,hrb,hpb⟩ := hIi _ ⟨hpr.1,insert_subset hy' subset_union_left,
              hpr.2.2⟩ (hsub.trans hpy) R hrr hir
            exact ⟨B,mem_union_left _ hB,hrb,hpb.trans hsub⟩
          · obtain ⟨B,hB,hrb,hpb⟩ := hOo _ ⟨hpr.1,subset_union_left,
              disjoint_insert_left.mpr ⟨hy',hpr.2.2⟩⟩ (hsub.trans hpy) R hrr hir
            exact ⟨B,mem_union_right _ hB,hrb,hpb.trans hsub⟩

noncomputable def smallSides (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :=
  search (farQuery G W S T U p) (boundary G) firstVertex (2*p) ∅ ∅

theorem smallSides_spec :
    (smallSides G W S T U p).family.card ≤ 4^p ∧
    (smallSides G W S T U p).calls + 1 ≤ 2*4^p ∧
    Cover G S T p (Legal G W S U) (smallSides G W S T U p).family := by
  have h := search_bounds (farQuery G W S T U p) (boundary G) firstVertex (2*p) ∅ ∅
  rw [pow_mul,show (2 : ℕ)^2 = 4 by decide] at h
  refine ⟨h.1,h.2,?_⟩
  have eq : Req G W S U ∅ ∅ = Legal G W S U := by
    funext A
    simp [Req]
  rw [← eq]
  exact search_cover farQuery_spec firstVertex_spec _ (fun _ _ => empty_subset _)
    (fun _ _ => by omega)

end Cut
end DFVS
