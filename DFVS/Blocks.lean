import DFVS.Recursive
import DFVS.MinCutTree

/-!
# Localizing cyclic components between two nested cuts

After removing both outgoing boundaries, a cyclic component is entirely
inside the smaller region, between the regions or outside the larger one.
A cyclic outer region gives a smaller plan. When both outer regions are
acyclic the next step needs to inspect only the middle.
-/

namespace DFVS.Recursive

open Finset Compression
open scoped Classical
noncomputable section
universe u

variable {q : Graph.{u}} {k : ℕ} {A B S R Y K : Finset q.V}

theorem induce_mono (q : Graph) : Monotone (fun A => (q.induce A).size) := by
  intro A B h
  have hc (X : Finset q.V) : Fintype.card (q.induce X).V = X.card := Fintype.card_coe _
  change (q.induce A).size ≤ (q.induce B).size
  rw [Graph.size, Graph.size, hc, hc]
  apply Nat.add_le_add (card_le_card h)
  let f : A → B := fun v => ⟨v,h v.property⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun w : B => w.val) he)
  apply card_le_card_of_injOn (fun e : A × A => (f e.1,f e.2))
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  · intro x _ y _ he
    exact Prod.ext (hf (congrArg Prod.fst he)) (hf (congrArg Prod.snd he))

@[simp] theorem induce_empty (q : Graph) : (q.induce ∅).size = 0 := by
  have hv : Fintype.card (q.induce ∅).V = 0 :=
    (Fintype.card_coe (∅ : Finset q.V)).trans card_empty
  have ha : arcCount (q.induce ∅).G = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    exact fun e _ => notMem_empty _ e.1.property
  rw [Graph.size,hv,ha,zero_add]

@[simp] theorem induce_univ (q : Graph) : (q.induce univ).size = q.size := by
  apply le_antisymm
  · have h := child_size (q := q) (A := univ) (B := ∅) (by simp)
    simpa using h
  · have hc : Fintype.card (q.induce univ).V = Fintype.card q.V :=
      (Fintype.card_coe (univ : Finset q.V)).trans card_univ
    rw [Graph.size,Graph.size,hc]
    apply Nat.add_le_add_left
    let f : q.V → (q.induce univ).V := fun v => ⟨v,mem_univ _⟩
    apply card_le_card_of_injOn (fun e : q.V × q.V => (f e.1,f e.2))
    · intro e he
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
    · intro x _ y _ he
      exact Prod.ext (congrArg (fun t => t.1.val) he) (congrArg (fun t => t.2.val) he)

/-- An outgoing boundary blocks all exits, including those on long walks. -/
theorem confined (h : Cut.boundary q.G A ⊆ S) {u v : q.V}
    (p : Pos q.G S u v) (hu : u ∈ A) : v ∈ A := by
  induction p with
  | single e =>
    by_contra hn
    exact e.2.2 (h ((Cut.mem_boundary q.G).mpr ⟨hn,u,hu,e.2.1⟩))
  | @tail w v _ e ih =>
    by_contra hn
    exact e.2.2 (h ((Cut.mem_boundary q.G).mpr ⟨hn,w,ih,e.2.1⟩))

/-- If a vertex on a cycle lies in A and its cyclic component lies there,
the induced graph on A has a cycle. -/
theorem cyclic_induce {u : q.V} (hu : u ∈ A) (p : Pos q.G S u u)
    (inside : ∀ w, Pos q.G S u w → Pos q.G S w u → w ∈ A) :
    ¬ FVS (q.induce A).G ∅ := by
  have lift {v} (f : Pos q.G S u v) (b : Pos q.G S v u) :
      ∃ hv : v ∈ A, Pos (q.induce A).G ∅ ⟨u,hu⟩ ⟨v,hv⟩ := by
    induction f with
    | @single v e =>
      exact ⟨inside v (.single e) b,.single ⟨notMem_empty _,e.2.1,notMem_empty _⟩⟩
    | @tail w v f e ih =>
      have step : Pos q.G S w v := .single e
      obtain ⟨_,hp⟩ := ih (step.trans b)
      exact ⟨inside v (Pos.trans f step) b,.tail hp ⟨notMem_empty _,e.2.1,notMem_empty _⟩⟩
  obtain ⟨_,pp⟩ := lift p p
  exact fun h => h _ pp

theorem Blocks.skip (hb : Blocks q S A B) (h : FVS (q.induce B).G ∅) :
    Blocks q S A ∅ := by
  refine ⟨by simp,hb.2.1,by simp,?_⟩
  intro u v f b
  rcases hb.2.2.2 u v f b with hh | hh
  · exact .inl hh
  · refine False.elim ((cyclic_induce hh.1 (f.trans b) ?_) h)
    intro w fw bw
    rcases hb.2.2.2 u w fw bw with ha | hw
    · exact False.elim (disjoint_left.mp hb.1 ha.1 hh.1)
    · exact hw.2

private theorem case_outer (hk : 1 ≤ k) (hcard : S.card ≤ 4*(k+1)^2)
    (h : Blocks q S A B) (hA : 2*(q.induce A).size ≤ q.size)
    (ha : ¬ FVS (q.induce A).G ∅) :
    Good q k (if FVS (q.induce B).G ∅ then ⟨S,A,∅,k⟩ else ⟨S,A,B,k-1⟩) := by
  split
  next hb =>
    refine ⟨hcard,h.skip hb,.inl ⟨rfl,?_⟩⟩
    change 2*((q.induce A).size + (q.induce ∅).size) ≤ q.size
    simpa
  next hb =>
    exact ⟨hcard,h,.inr ⟨Nat.sub_add_cancel hk,.inl ⟨ha,hb⟩⟩⟩

theorem Blocks.swap (h : Blocks q S A B) : Blocks q S B A :=
  ⟨h.1.symm,h.2.2.1,h.2.1,fun u v f b => (h.2.2.2 u v f b).symm⟩

/-- One region cut, possibly accompanied by additional deleted vertices. -/
theorem Blocks.cut (h : Blocks q S B ∅) (hk : Cut.boundary q.G R ⊆ K) :
    Blocks q (S ∪ K) ((B ∩ R) \ K) ((B \ R) \ K) := by
  have hd (X : Finset q.V) (hx : X ⊆ B) : Disjoint (X \ K) (S ∪ K) := by
    apply disjoint_left.mpr
    intro v hv hs
    obtain ⟨hv,hk'⟩ := mem_sdiff.mp hv
    exact (mem_union.mp hs).elim (disjoint_left.mp h.2.1 (hx hv)) hk'
  refine ⟨?_,hd _ inter_subset_left,hd _ sdiff_subset,?_⟩
  · apply disjoint_left.mpr
    intro v hv hv'
    exact (mem_sdiff.mp (mem_sdiff.mp hv').1).2 (mem_inter.mp (mem_sdiff.mp hv).1).2
  · intro u v f b
    obtain ⟨hu,hv⟩ := (h.2.2.2 u v (f.mono subset_union_left) (b.mono subset_union_left)).resolve_right
      (fun he => notMem_empty _ he.1)
    have huk : u ∉ K := fun h => f.left (mem_union_right _ h)
    have hvk : v ∉ K := fun h => f.right (mem_union_right _ h)
    have hc := hk.trans (show K ⊆ S ∪ K from subset_union_right)
    by_cases hr : u ∈ R
    · exact .inl ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨hu,hr⟩,huk⟩,
        mem_sdiff.mpr ⟨mem_inter.mpr ⟨hv,confined hc f hr⟩,hvk⟩⟩
    · exact .inr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,hr⟩,huk⟩,
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,fun h => hr (confined hc b h)⟩,hvk⟩⟩

theorem Blocks.inter (hA : Blocks q S A ∅) (hB : Blocks q S B ∅) :
    Blocks q S (A ∩ B) ∅ := by
  refine ⟨by simp,hA.2.1.mono_left inter_subset_left,by simp,?_⟩
  intro u v f b
  obtain ⟨ha,ha'⟩ := (hA.2.2.2 u v f b).resolve_right (fun he => notMem_empty _ he.1)
  obtain ⟨hb,hb'⟩ := (hB.2.2.2 u v f b).resolve_right (fun he => notMem_empty _ he.1)
  exact .inl ⟨mem_inter.mpr ⟨ha,hb⟩,mem_inter.mpr ⟨ha',hb'⟩⟩

/-- The tests are acyclicity tests on induced subgraphs. A successful
outer test yields a half-size child or two children with reduced budget. -/
def regionPlan (q : Graph) (k : ℕ) (S B R Y : Finset q.V) : Option (Plan q) :=
  let K := Cut.boundary q.G R ∪ Cut.boundary q.G Y
  let L := (B ∩ R) \ K
  let D := (B \ Y) \ K
  if ¬ FVS (q.induce L).G ∅ then
    let rest := (B \ R) \ K
    some (if FVS (q.induce rest).G ∅ then ⟨S ∪ K,L,∅,k⟩ else ⟨S ∪ K,L,rest,k-1⟩)
  else if ¬ FVS (q.induce D).G ∅ then
    let rest := (B ∩ Y) \ K
    some (if FVS (q.induce rest).G ∅ then ⟨S ∪ K,D,∅,k⟩ else ⟨S ∪ K,D,rest,k-1⟩)
  else none

theorem regionPlan_spec (hB : Blocks q S B ∅) (_hRY : R ⊆ Y)
    (hR : 2*(q.induce R).size ≤ q.size) (hY : q.size ≤ 2*(q.induce Y).size)
    (hcard : (S ∪ (Cut.boundary q.G R ∪ Cut.boundary q.G Y)).card ≤ 4*(k+1)^2)
    (hk : 1 ≤ k) :
    match regionPlan q k S B R Y with
    | some p => Good q k p
    | none => Blocks q (S ∪ (Cut.boundary q.G R ∪ Cut.boundary q.G Y))
        ((B ∩ (Y \ R)) \ (Cut.boundary q.G R ∪ Cut.boundary q.G Y)) ∅ := by
  let K := Cut.boundary q.G R ∪ Cut.boundary q.G Y
  let L := (B ∩ R) \ K
  let D := (B \ Y) \ K
  have hl := hB.cut (show Cut.boundary q.G R ⊆ K from subset_union_left)
  have hr := (hB.cut (show Cut.boundary q.G Y ⊆ K from subset_union_right)).swap
  unfold regionPlan
  dsimp only
  by_cases hl' : ¬ FVS (q.induce L).G ∅
  · rw [if_pos hl']
    have hs : L ⊆ R := sdiff_subset.trans inter_subset_right
    exact case_outer hk hcard hl ((Nat.mul_le_mul_left _ (induce_mono q hs)).trans hR) hl'
  rw [if_neg hl']
  by_cases hr' : ¬ FVS (q.induce D).G ∅
  · rw [if_pos hr']
    have hs : Disjoint D Y :=
      disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).2
    have he := child_size (q := q) hs
    have hhalf : 2*(q.induce D).size ≤ q.size := by omega
    exact case_outer hk hcard hr hhalf hr'
  rw [if_neg hr']
  have h := (hr.swap.skip (not_not.mp hr')).inter (hl.swap.skip (not_not.mp hl'))
  have he : (B ∩ Y) \ K ∩ ((B \ R) \ K) = (B ∩ (Y \ R)) \ K := by
    ext v
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [he] at h
  exact h

theorem region_cases (hB : Blocks q S B ∅) (hRY : R ⊆ Y)
    (hR : 2*(q.induce R).size ≤ q.size) (hY : q.size ≤ 2*(q.induce Y).size)
    (hcard : (S ∪ (Cut.boundary q.G R ∪ Cut.boundary q.G Y)).card ≤ 4*(k+1)^2)
    (hk : 1 ≤ k) :
    (∃ p, Good q k p) ∨ Blocks q (S ∪ (Cut.boundary q.G R ∪ Cut.boundary q.G Y))
      ((B ∩ (Y \ R)) \ (Cut.boundary q.G R ∪ Cut.boundary q.G Y)) ∅ := by
  have h := regionPlan_spec hB hRY hR hY hcard hk
  cases he : regionPlan q k S B R Y with
  | some p => exact .inl ⟨p,by simpa only [he] using h⟩
  | none => exact .inr (by simpa only [he] using h)

end
end DFVS.Recursive
