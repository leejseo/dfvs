import DFVS.Full
import DFVS.Select
import DFVS.Tree

/-!
# Directed feedback sets

Main statements in the scan model of Accounting, Measured and Full.
Both solvers are closed over their input graphs and budgets.
The natural-number budget includes zero. Loops require no preprocessing.
-/

namespace DFVS
open Finset Compression
open scoped Classical
noncomputable section
universe u
variable {V E : Type u} [Fintype V] [Fintype E]

def dfvs (G : V → V → Prop) (k : ℕ) : Run V :=
  Recursive.algorithm ⟨V,inferInstance,G⟩ k

/-- Proposition 9. The solution and failure specifications refer to the
same run as the cost. The second bound uses Appendix A. -/
theorem proposition9 (G : V → V → Prop) (W : Finset V) (b : ℕ)
    (hw : FVS G W) (hne : W.Nonempty) :
    let r := measuredCall G W b
    (∀ X, r.out = some X → X.card ≤ b ∧ Disjoint X W ∧ FVS G X) ∧
    (r.out = none → ∀ X : Finset V, X.card ≤ b → Disjoint X W → ¬ FVS G X) ∧
    r.work ≤ 2^(3*b*logStar W.card + 34*(W.card+b+1)) * (Fintype.card V + arcCount G) ∧
    r.work ≤ 2^(b*logStar W.card + 34*(W.card+b+1)) * (Fintype.card V + arcCount G) := by
  dsimp only
  rw [measuredCall_out hne]
  obtain ⟨yes,no⟩ := disjoint_correct G W b hw hne
  exact ⟨yes,no,measuredCall_le hne (show 1 ≤ 3 by decide) b,by
    simpa only [disjointTime,one_mul] using
      measuredCall_le (G := G) hne (show 1 ≤ 1 by decide) b⟩

/-- Theorem 1 before absorbing the linear term. -/
theorem theorem1_explicit (G : V → V → Prop) (k : ℕ) :
    Minimum G k (dfvs G k) ∧
    (dfvs G k).work ≤ 2^(3*k*logStar k + 85*(k+1)) * (Fintype.card V + arcCount G) :=
  Recursive.algorithm_spec (show 1 ≤ 3 by decide)
    ⟨V,inferInstance,G⟩ k

/-- Theorem 1 in the form 2^O(k log* k) times the input size. -/
theorem theorem1 (G : V → V → Prop) (k : ℕ) (hk : 2 ≤ k) :
    Minimum G k (dfvs G k) ∧
    (dfvs G k).work ≤ 2^(173*k*logStar k) * (Fintype.card V + arcCount G) := by
  obtain ⟨hm,ht⟩ := theorem1_explicit G k
  exact ⟨hm,ht.trans (coarse_time_asymptotic 3 85 _ _ hk)⟩

/-- Theorem 2. The leading coefficient is one. A successful answer is
minimum even among solutions with no budget restriction. -/
theorem theorem2 (G : V → V → Prop) (k : ℕ) :
    Minimum G k (dfvs G k) ∧
    (dfvs G k).work ≤ 2^(k*logStar k + 83*(k+1)) * (Fintype.card V + arcCount G) := by
  have h := Recursive.algorithm_spec (show 1 ≤ 1 by decide)
    ⟨V,inferInstance,G⟩ k
  simpa only [dfvs,fullTime,one_mul] using h

theorem no_answer_iff (G : V → V → Prop) (k : ℕ) :
    (dfvs G k).out = none ↔ ¬ ∃ X : Finset V, X.card ≤ k ∧ FVS G X := by
  obtain ⟨yes,no⟩ := (theorem2 G k).1.1
  exact ⟨fun h ⟨X,hc,hf⟩ => no h X hc hf, fun h => by
    cases e : (dfvs G k).out with
    | none => rfl
    | some X => exact (h ⟨X,yes X e⟩).elim⟩

/-- Parallel input arcs collapse into a relation for vertex deletion. -/
theorem multigraph (tail head : E → V) (k : ℕ) :
    let G := Arcs.remaining tail head ∅
    Minimum G k (dfvs G k) ∧
    (dfvs G k).work ≤ 2^(k*logStar k + 83*(k+1)) * (Fintype.card V + Fintype.card E) := by
  let G := Arcs.remaining tail head ∅
  have h : arcCount G ≤ Fintype.card E := by
    have hs : (univ.filter fun e : V × V => G e.1 e.2) ⊆
        univ.image (fun j => (tail j,head j)) := by
      intro e he
      obtain ⟨j,_,h₁,h₂⟩ := (mem_filter.mp he).2
      exact mem_image.mpr ⟨j,mem_univ _,Prod.ext h₁ h₂⟩
    exact (card_le_card hs).trans (card_image_le.trans_eq card_univ)
  obtain ⟨hm,ht⟩ := theorem2 G k
  exact ⟨hm,ht.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left h _))⟩

/-- Include a scan of the new graph in the charge for subdivision. -/
def dfas (tail head : E → V) (k : ℕ) : Run E :=
  let r := projectRun (dfvs (Arcs.subdivide tail head k) k)
  ⟨r.out,r.work + ((k+1)*Fintype.card V + Fintype.card E + 2*(k+1)*Fintype.card E)⟩

theorem corollary10 (tail head : E → V) (k : ℕ) :
    let r := dfas tail head k
    ArcCorrect tail head k r ∧
    (∀ X, r.out = some X → ∀ Y, Arcs.FAS tail head Y → X.card ≤ Y.card) ∧
    r.work ≤ 2^(k*logStar k + 86*(k+1)) * (Fintype.card V + Fintype.card E) := by
  let G := Arcs.subdivide tail head k
  obtain ⟨hm,ht⟩ := theorem2 G k
  refine ⟨project_correct hm.1,?_,?_⟩
  · intro X hx Y hy
    obtain ⟨Z,he,rfl⟩ := Option.map_eq_some_iff.mp hx
    exact (Arcs.project_card Z).trans ((hm.2 Z he (Arcs.lift k Y)
      (Arcs.lift_fvs hy k)).trans_eq (Arcs.lift_card k Y))
  · let n := (k+1)*Fintype.card V + Fintype.card E
    let m := 2*(k+1)*Fintype.card E
    change (dfvs G k).work + (n+m) ≤ _
    have e : (dfvs G k).work ≤ fullTime 1 83 k n m := by
      unfold G at ht
      rw [Arcs.vertex_count,arcCount,Arcs.arc_count] at ht
      simpa only [fullTime,one_mul] using ht
    have hb : n+m ≤ fullTime 1 83 k n m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have h' : fullTime 1 83 k n m + fullTime 1 83 k n m ≤ fullTime 1 84 k n m := by
      unfold fullTime
      rw [← add_mul,← two_mul,← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have r := ((Nat.add_le_add e hb).trans h').trans (arc_time_le 1 84 k _ _)
    simpa only [fullTime,one_mul] using r

theorem corollary10_coarse (tail head : E → V) {k : ℕ} (hk : 2 ≤ k) :
    (dfas tail head k).work ≤ 2^(173*k*logStar k) * (Fintype.card V + Fintype.card E) := by
  have he := coarse_time_asymptotic 1 86 (Fintype.card V) (Fintype.card E) hk
  simp only [fullTime,one_mul] at he
  exact (corollary10 tail head k).2.2.trans he

end
end DFVS
