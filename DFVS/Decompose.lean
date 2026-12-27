import DFVS.Pivot
import DFVS.Blocks

/-!
Recursive compression without assuming Theorem 3. The local procedure tests
a nested pair of minimum cuts. Removing their boundaries isolates the two
outer regions and the gap. A cycle in an outer region gives either two cyclic
subinstances or one instance of at most half the size. Otherwise the root
cut value increases, and a value above k certifies a budget decrease.
-/
namespace DFVS.Recursive
open Finset Cut Median
open scoped Classical
noncomputable section
universe u
variable {q : Graph.{u}} {v : q.V} {B S R Y M : Finset q.V} {k t : ℕ}

def finiteSelector : Selector.{u} := fun q v B _ μ =>
  if h : ∃ X, Optimal q.G (univ \ B) v μ X then
    let h' := junction_exists q.G (univ \ B) v μ (mass q) h
    (h'.choose,h'.choose_spec.choose)
  else (∅,∅)

theorem finite_balanced : Balanced finiteSelector.{u} := by
  intro q v B k μ _ _ h _
  simp only [finiteSelector,dif_pos h]
  exact (junction_exists q.G (univ \ B) v μ (mass q) h).choose_spec.choose_spec

/-- The counter records how many root queries were performed. -/
def descend (select : Selector.{u}) (q : Graph.{u}) (v : q.V) (k : ℕ) :
    ℕ → Finset q.V → Finset q.V → Plan q × ℕ
  | 0, S, B => (shrink q k S B, 0)
  | t+1, S, B =>
    match rootQuery q v B k with
    | none => (shrink q k S B, 1)
    | some M =>
      let pair := select q v B k (boundary q.G M).card
      let R := pair.1
      let Y := pair.2
      match regionPlan q k S B R Y with
      | some plan => (plan, 1)
      | none =>
        let next := descend select q v k t (extend q S R Y) (gap q B R Y)
        (next.1,next.2+1)

theorem descend_spec {select : Selector.{u}} (bal : Balanced select) (hk : 1 ≤ k)
    (hv : Pos q.G ∅ v v) (st : Stage q v k t S B) :
    Good q k (descend select q v k t S B).1 ∧ (descend select q v k t S B).2 ≤ t := by
  induction t generalizing S B with
  | zero =>
    rw [descend]
    exact ⟨shrink_good hk (by simpa using st.size) st.blocks st.root
      (by simpa using st.progress),le_rfl⟩
  | succ t ih =>
    have hsz := st.size
    rw [Nat.succ_mul] at hsz
    cases hm : rootQuery q v B k with
    | none =>
      simp only [descend,hm]
      exact ⟨shrink_good hk (by omega) st.blocks st.root
        ((rootQuery_spec q v B k).1 hm), Nat.succ_pos _⟩
    | some M =>
      obtain ⟨hM,hmk,hmin⟩ := (rootQuery_spec q v B k).2 M hm
      have hp := root_cut_pos hv hM
      let pair := select q v B k (boundary q.G M).card
      let R := pair.1
      let Y := pair.2
      have hj : Junction q.G (univ \ B) v (boundary q.G M).card (mass q) R Y :=
        bal q v B k _ hp hmk ⟨M,hM,rfl⟩ hmin
      obtain ⟨hsize,hgap⟩ := hj.bounds hp hmin
      have hR : 2 * (q.induce R).size ≤ q.size := by
        rcases hj.light with he|he
        · simp [he]
        simpa only [mass,induce_univ] using he.2
      have hY : q.size ≤ 2 * (q.induce Y).size := by
        rcases hj.heavy with he|he
        · rw [he,induce_univ]; omega
        simpa only [mass,induce_univ] using he.2.le
      have hcard : (S ∪ (boundary q.G R ∪ boundary q.G Y)).card ≤ 4*(k+1)^2 :=
        (card_union_le _ _).trans (by omega)
      have hpl := regionPlan_spec st.blocks hj.sub hR hY hcard hk
      cases he : regionPlan q k S B R Y with
      | some plan =>
        simp only [he] at hpl
        dsimp only [R,Y,pair] at he
        simp only [descend,hm,he]
        exact ⟨hpl,Nat.succ_pos _⟩
      | none =>
        simp only [he] at hpl
        obtain ⟨hgood,hlen⟩ := ih (next_stage st hM hmk hmin hsize hgap hpl)
        dsimp only [R,Y,pair] at he
        simp only [descend,hm,he]
        exact ⟨hgood,Nat.succ_le_succ hlen⟩

/-- No strong connectivity assumption is necessary. A vertex on any
remaining cycle is a valid pivot. This also covers loops. -/
def splitWith (select : Selector.{u}) : Split.{u} := fun q k =>
  if h : (Cycle.cyclic q.G ∅).Nonempty then
    if k = 0 then none
    else some (descend select q (Cycle.pivot h) k (k+1) {(Cycle.pivot h)} (univ \ {(Cycle.pivot h)})).1
  else some ⟨∅,∅,∅,k⟩

theorem split_structural {select : Selector.{u}} (bal : Balanced select) :
    Structural (splitWith select) := by
  intro q k _
  unfold splitWith
  split
  · rename_i h
    split
    · rename_i he
      subst k
      refine ⟨fun _ => ?_,by simp⟩
      rintro ⟨X,hc,hf⟩
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)] at hf
      exact hf (Cycle.pivot h) (Cycle.pivot_spec h)
    · rename_i he
      refine ⟨by simp,fun p hp => ?_⟩
      rw [← Option.some.inj hp]
      exact (descend_spec bal (Nat.pos_of_ne_zero he) (Cycle.pivot_spec h)
        (start_stage q (Cycle.pivot h) k)).1
  · rename_i h
    refine ⟨by simp,fun p hp => ?_⟩
    rw [← Option.some.inj hp]
    refine ⟨by simp,⟨by simp,by simp,by simp,fun u _ hu hw => ?_⟩,.inl ⟨rfl,?_⟩⟩
    · exact (h ⟨u,Cycle.mem_cyclic.mpr (hu.trans hw)⟩).elim
    · change 2*((q.induce ∅).size + (q.induce ∅).size) ≤ q.size
      simp

/-- At most k+1 rounds, with at most k+1 residual searches per root flow.
The cost model charges a round (k+1)^2 input scans, including the SCC sweep. -/
theorem split_rounds {select : Selector.{u}} (bal : Balanced select)
    (hk : 1 ≤ k) (hv : Pos q.G ∅ v v) :
    (descend select q v k (k+1) {v} (univ \ {v})).2 * ((k+1)^2 * q.size) ≤ fee k q.size := by
  have h := (descend_spec bal hk hv (start_stage q v k)).2
  exact (Nat.mul_le_mul_right _ h).trans_eq (by unfold fee; ring)

end
end DFVS.Recursive
