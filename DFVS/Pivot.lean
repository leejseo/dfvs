import DFVS.RootCut
import DFVS.Median

/-!
A local replacement for the recursive-compression premise. At a fixed
vertex v on a cycle keep a block B containing every cycle left by S.
Forbid deletions outside B in the positive-return cut. If a median pair
does not give a smaller instance immediately, protect everything outside
its middle region. Uncrossing forces the minimum value to increase.
-/
namespace DFVS.Recursive
open Finset Cut Median
open scoped Classical
noncomputable section
universe u
variable {q : Graph.{u}} {v : q.V} {B S R Y M : Finset q.V} {k t : ℕ}

def mass (q : Graph) (X : Finset q.V) := (q.induce X).size

abbrev Selector := (q : Graph.{u}) → q.V → Finset q.V → ℕ → ℕ → Finset q.V × Finset q.V

def Balanced (select : Selector.{u}) : Prop :=
  ∀ (q : Graph) (v : q.V) (B : Finset q.V) (k μ : ℕ),
    0 < μ → μ ≤ k → (∃ M, Optimal q.G (univ \ B) v μ M) →
    (∀ A, Allowed q v B A → μ ≤ (boundary q.G A).card) →
    let pair := select q v B k μ
    Junction q.G (univ \ B) v μ (mass q) pair.1 pair.2

def gap (q : Graph) (B R Y : Finset q.V) :=
  (B ∩ (Y \ R)) \ (boundary q.G R ∪ boundary q.G Y)

def extend (q : Graph) (S R Y : Finset q.V) :=
  S ∪ (boundary q.G R ∪ boundary q.G Y)

structure Stage (q : Graph) (v : q.V) (k t : ℕ) (S B : Finset q.V) : Prop where
  root : v ∉ B
  blocks : Blocks q S B ∅
  size : S.card + t*(2*k) ≤ 4*(k+1)^2
  progress : ∀ A, Allowed q v B A → k < (boundary q.G A).card + t

theorem start_stage (q : Graph) (v : q.V) (k : ℕ) :
    Stage q v k (k+1) {v} (univ \ {v}) := by
  refine ⟨by simp,⟨by simp,sdiff_disjoint,by simp,?_⟩,?_,fun _ _ => by omega⟩
  · intro u w p _
    exact Or.inl ⟨mem_sdiff.mpr ⟨mem_univ _,p.left⟩,mem_sdiff.mpr ⟨mem_univ _,p.right⟩⟩
  · rw [card_singleton]
    nlinarith [Nat.zero_le (k^2)]

theorem next_stage (st : Stage q v k (t+1) S B)
    (hM : Allowed q v B M) (hk : (boundary q.G M).card ≤ k)
    (hmin : ∀ A, Allowed q v B A → (boundary q.G M).card ≤ (boundary q.G A).card)
    (hsize : (boundary q.G R ∪ boundary q.G Y).card ≤ 2*(boundary q.G M).card)
    (hgap : ∀ A, Optimal q.G (univ \ B) v (boundary q.G M).card A →
      ¬ boundary q.G A ⊆ (Y \ R) \ (boundary q.G R ∪ boundary q.G Y))
    (hb : Blocks q (extend q S R Y) (gap q B R Y) ∅) :
    Stage q v k t (extend q S R Y) (gap q B R Y) := by
  have sub : gap q B R Y ⊆ B := sdiff_subset.trans inter_subset_left
  refine ⟨fun h => st.root (sub h),hb,?_,?_⟩
  · have h := st.size
    rw [Nat.succ_mul] at h
    exact (Nat.add_le_add_right (card_union_le _ _) _).trans (by omega)
  intro A hA
  obtain ⟨hv,hd,he⟩ := allowed_iff.mp hA
  have ha : Allowed q v B A := allowed_iff.mpr ⟨hv,hd.trans sub,he⟩
  have hne : (boundary q.G A).card ≠ (boundary q.G M).card := by
    intro eq
    apply hgap A ⟨ha,eq⟩
    intro u hu
    obtain ⟨huy,huk⟩ := mem_sdiff.mp (hd hu)
    exact mem_sdiff.mpr ⟨(mem_inter.mp huy).2,huk⟩
  have := st.progress M hM
  have := hmin A ha
  omega

end
end DFVS.Recursive
