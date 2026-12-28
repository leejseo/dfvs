import DFVS.RamDivision
import DFVS.RamGraphSearch

/-!
# Indexed tests of the two exterior regions

All four candidate masks are materialized. We test them by suppressing
their complements. No relabelling or restriction of the adjacency
tables takes place during these tests.
-/

namespace DFVS.Indexed
open Recursive Finset

theorem outside_iff (q : Graph) [DecidableEq q.V] (A : Finset q.V) :
    FVS q.G (univ \ A) ↔ FVS (q.induce A).G ∅ := by
  constructor
  · intro h u p
    apply h u.val
    exact Relation.TransGen.lift
      (r := fun x y : A => x ∉ (∅ : Finset A) ∧ q.G x.val y.val ∧ y ∉ (∅ : Finset A))
      (p := fun x y : q.V => x ∉ univ \ A ∧ q.G x y ∧ y ∉ univ \ A)
      Subtype.val (fun x y e => ⟨by simp,e.2.1,by simp⟩) _ _ p
  · intro h u p
    apply cyclic_induce (q := q) (A := A) (by simpa using p.left) p _ h
    intro w f _
    simpa using f.right

namespace Data
variable {V : Type} [Fintype V] [i : DecidableEq V] {d : Data V}

def acyclicRegion (d : Data V) (A : Mask V) : Code Bool := do
  let X ← d.materialize (diff one A)
  let r ← d.pivot X
  return r.isNone

theorem Valid.acyclicRegion (hd : d.Valid) (A : Mask V) :
    (d.acyclicRegion A).val = true ↔ FVS (d.graph.induce (read A)).G ∅ := by
  simp only [Data.acyclicRegion,Code.val_bind,hd.materialize,Code.val_pure,
    Option.isNone_iff_eq_none,(hd.pivot _).1,read_diff,read_one]
  exact @outside_iff d.graph i _

theorem time_acyclicRegion (d : Data V) (A : Mask V) :
    (d.acyclicRegion A).time ≤ 136*d.vol := by
  have ht := d.time_pivot (d.materialize (diff one A)).val
  simp only [acyclicRegion,Code.time_bind,Code.time_pure,time_materialize]
  unfold vol at *
  omega

def finishRegion (d : Data V) (k : ℕ) (S L R : Mask V) : Code (Division V) := do
  let ok ← d.acyclicRegion R
  return if ok then ⟨S,L,zero,k⟩ else ⟨S,L,R,k-1⟩

open scoped Classical in
theorem Valid.finishRegion (hd : d.Valid) (k : ℕ) (S L R : Mask V) :
    ((d.finishRegion k S L R).val).plan d =
      if FVS (d.graph.induce (read R)).G ∅ then ⟨read S,read L,∅,k⟩
      else ⟨read S,read L,read R,k-1⟩ := by
  simp only [Data.finishRegion,Code.val_bind,Code.val_pure]
  split
  next h => rw [if_pos ((hd.acyclicRegion R).mp h)]; simp [Division.plan]; exact @read_zero V _
  next h => rw [if_neg ((hd.acyclicRegion R).not.mp h)]; rfl

theorem time_finishRegion (d : Data V) (k : ℕ) (S L R : Mask V) :
    (d.finishRegion k S L R).time ≤ 138*d.vol := by
  have ht := d.time_acyclicRegion R
  have hv : 0 < d.vol := Nat.succ_pos _
  simp only [finishRegion,Code.time_bind,Code.time_pure]
  omega

def regions (d : Data V) (k : ℕ) (S B R Y : Mask V) :
    Code (Option (Division V) × Mask V × Mask V) := do
  let br ← d.boundary R
  let by' ← d.boundary Y
  let K ← d.materialize (cup br by')
  let nextS ← d.materialize (cup S K)
  let nextB ← d.materialize (diff (capM B (diff Y R)) K)
  let left ← d.materialize (diff (capM B R) K)
  let right ← d.materialize (diff (diff B Y) K)
  let restL ← d.materialize (diff (diff B R) K)
  let restR ← d.materialize (diff (capM B Y) K)
  let okL ← d.acyclicRegion left
  let okR ← d.acyclicRegion right
  let pl ← d.finishRegion k nextS left restL
  let pr ← d.finishRegion k nextS right restR
  return ((if okL then if okR then none else some pr else some pl),nextS,nextB)

theorem time_regions (d : Data V) (k : ℕ) (S B R Y : Mask V) :
    (d.regions k S B R Y).time ≤ 600*d.vol := by
  simp only [regions,Code.time_bind,Code.time_pure,time_boundary,time_materialize]
  have h : 0 < d.vol := Nat.succ_pos _
  have hw : d.vs.length + d.es.length < d.vol := Nat.lt_succ_self _
  generalize (d.materialize (cup (d.boundary R).val (d.boundary Y).val)).val = K
  generalize (d.materialize (diff (capM B R) K)).val = L
  generalize (d.materialize (diff (diff B Y) K)).val = D
  generalize (d.materialize (diff (diff B R) K)).val = L'
  generalize (d.materialize (diff (capM B Y) K)).val = D'
  generalize (d.materialize (cup S K)).val = T
  have hl := d.time_acyclicRegion L
  have hr := d.time_acyclicRegion D
  have h₁ := d.time_finishRegion k T L L'
  have h₂ := d.time_finishRegion k T D D'
  omega

theorem Valid.regions (hd : d.Valid) (k : ℕ) (S B R Y : Mask V) :
    let z := (d.regions k S B R Y).val
    z.1.map (fun p => p.plan d) = regionPlan d.graph k (read S) (read B) (read R) (read Y) ∧
    read z.2.1 = extend d.graph (read S) (read R) (read Y) ∧
    read z.2.2 = gap d.graph (read B) (read R) (read Y) := by
  have e : i = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  subst i
  classical
  simp only [Data.regions,Code.val_bind,Code.val_pure,hd.materialize]
  refine ⟨?_,?_,?_⟩
  · simp only [apply_ite (Option.map _),Option.map_some,Option.map_none,
      hd.finishRegion,hd.acyclicRegion]
    unfold regionPlan
    dsimp only
    rw [ite_not,ite_not]
    have er (A : Mask V) : @read d.graph.V d.graph.fin A = @read V _ A := rfl
    let K := cup (d.boundary R).val (d.boundary Y).val
    let T : Finset V := Cut.boundary d.rel (read R) ∪ Cut.boundary d.rel (read Y)
    have ef (X : Mask V) (Z : Finset V) (hz : read X = Z) :
        FVS (d.graph.induce (@read d.graph.V d.graph.fin (@diff V X K))).G ∅ =
        FVS (d.graph.induce (Z \ T)).G ∅ := by
      apply congrArg (fun A : Finset V => FVS (d.graph.induce A).G ∅)
      change @read V _ (diff X K) = _
      simp only [K,T,read_diff,hz,read_cup,hd.boundary]
      rfl
    have h₁ := ef _ _ (read_capM B R)
    have h₂ := ef _ _ (read_diff B Y)
    have h₃ := ef _ _ (read_capM B Y)
    have h₄ := ef _ _ (read_diff B R)
    dsimp only [K] at h₁ h₂ h₃ h₄
    simp only [h₁,h₂,h₃,h₄,er,read_diff,read_cup,read_capM,hd.boundary]
    rfl
  · rw [read_cup,read_cup,hd.boundary,hd.boundary]
    rfl
  · rw [read_diff,read_capM,read_diff,read_cup,hd.boundary,hd.boundary]
    rfl

end Data
end DFVS.Indexed
