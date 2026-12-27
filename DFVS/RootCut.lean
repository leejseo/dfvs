import DFVS.Recursive
import DFVS.Network

/-! A root on a cycle and cuts blocking every positive return to it.
Only vertices of B may be charged to a cut. Once no such cut fits,
every solution must spend one deletion outside B. -/
namespace DFVS.Recursive
open Finset Cut
open scoped Classical
noncomputable section
universe u
variable {q : Graph.{u}} {v : q.V} {B S X A : Finset q.V} {k : ℕ}

abbrev Allowed (q : Graph) (v : q.V) (B A : Finset q.V) :=
  Legal q.G (univ \ B) {v} {v} A

theorem allowed_iff : Allowed q v B A ↔
    v ∈ A ∧ boundary q.G A ⊆ B ∧ ∀ u ∈ A, ¬ q.G u v := by
  constructor
  · intro h
    refine ⟨h.1 (mem_singleton_self _),?_,fun u hu => h.2.2 u hu v (mem_singleton_self _)⟩
    intro w hw
    obtain ⟨hn,u,hu,e⟩ := (mem_boundary _).mp hw
    by_contra hnb
    exact hn (h.2.1 u hu w (mem_sdiff.mpr ⟨mem_univ _,hnb⟩) e)
  · rintro ⟨hv,hd,hno⟩
    refine ⟨singleton_subset_iff.mpr hv,?_,fun u hu w hw => ?_⟩
    · intro u hu w hw e
      by_contra hn
      exact (mem_sdiff.mp hw).2 (hd ((mem_boundary _).mpr ⟨hn,u,hu,e⟩))
    · rw [mem_singleton.mp hw]
      exact hno u hu

theorem root_cut_pos (hv : Pos q.G ∅ v v) (ha : Allowed q v B A) :
    0 < (boundary q.G A).card := by
  by_contra! hn
  have h0 := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  obtain ⟨hin,_,hout⟩ := allowed_iff.mp ha
  have hsub : Reach q.G ∅ {v} ⊆ A := by
    simpa only [h0] using reach_projection (G := q.G) (singleton_subset_iff.mpr hin)
  cases hv with
  | single e => exact hout v hin e.2.1
  | @tail a _ p e =>
    exact hout a (hsub (mem_Reach.mpr ⟨e.1,v,mem_singleton_self _,Or.inr p⟩)) e.2.1

theorem solution_cut (hf : FVS q.G X) (hv : v ∉ B) (hx : X ⊆ B) :
    Allowed q v B (Reach q.G X {v}) := by
  have hvx : v ∉ X := fun h => hv (hx h)
  refine allowed_iff.mpr ⟨mem_Reach.mpr ⟨hvx,v,mem_singleton_self _,Or.inl rfl⟩,
    boundary_reach.trans hx,?_⟩
  intro u hu e
  obtain ⟨hu',w,hw,p⟩ := mem_Reach.mp hu
  rw [mem_singleton.mp hw] at p
  apply hf v
  rcases p with rfl|p
  · exact .single ⟨hu',e,hvx⟩
  · exact .tail p ⟨hu',e,hvx⟩

def shrink (q : Graph) (k : ℕ) (S B : Finset q.V) : Plan q :=
  ⟨S,B,∅,k-1⟩

theorem shrink_good (hk : 1 ≤ k) (hs : S.card ≤ 4*(k+1)^2)
    (hb : Blocks q S B ∅) (hv : v ∉ B)
    (no : ∀ A, Allowed q v B A → k < (boundary q.G A).card) :
    Good q k (shrink q k S B) := by
  refine ⟨hs,hb,Or.inr ⟨Nat.sub_add_cancel hk,Or.inr ?_⟩⟩
  rintro ⟨X,hc,hf⟩
  have hn : ¬ X ⊆ B := fun h =>
    (no _ (solution_cut hf hv h)).not_ge ((card_le_card boundary_reach).trans hc)
  have hlt : (X ∩ B).card < X.card :=
    card_lt_card ⟨inter_subset_left,fun h => hn (h.trans inter_subset_right)⟩
  refine ⟨X ∩ B,by change (X ∩ B).card ≤ k-1; omega,?_⟩
  apply combine hb subset_union_left
  · apply (project_solution B hf).mono
    intro x hx
    exact mem_subtype.mpr (mem_union_right _ (mem_inter.mpr ⟨mem_subtype.mp hx,x.2⟩))
  · intro x
    exact (notMem_empty _ x.2).elim

def rootQuery (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) :=
  Net.flowQuery q.G (univ \ B) {v} ∅ {v} k ∅ ∅

theorem rootQuery_spec (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) :
    (rootQuery q v B k = none → ∀ A, Allowed q v B A → k < (boundary q.G A).card) ∧
    (∀ M, rootQuery q v B k = some M → Allowed q v B M ∧ (boundary q.G M).card ≤ k ∧
      ∀ A, Allowed q v B A → (boundary q.G M).card ≤ (boundary q.G A).card) := by
  have h := Net.flowQuery_spec (G := q.G) (W := univ \ B) (S := {v}) (T := ∅)
    (U := {v}) (p := k) ∅ ∅
  simp only [Req,empty_subset,Finset.disjoint_empty_left,and_true,price_eq,empty_inter,card_empty,
    Nat.add_zero] at h
  exact ⟨fun e A hA => lt_of_not_ge (h.1 e A hA),fun M e =>
    ⟨(h.2 M e).1,(h.2 M e).2.1,(h.2 M e).2.2.1⟩⟩

end
end DFVS.Recursive
