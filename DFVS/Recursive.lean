import DFVS.Reduction
import DFVS.Algorithm

/-!
# Recursive compression from a structural decomposition

We specialize the recursion of Lokshtanov, Ramanujan and Saurabh
(arXiv:1609.04347, Section 3) to DFVS. The local rule allows a quadratic bound
on the size of S in Lemma 1.1. DFVS.Decompose constructs the required
cyclic blocks after removal of S and proves the local rule.

Calls use the subtypes of remaining vertices. We charge one (k+1)^3 times
input-size unit to decomposition and the measured charge of the known-set
compression routine to recombination.
-/

namespace DFVS.Recursive
open Finset Compression
open scoped Classical
noncomputable section
universe u

structure Graph where
  V : Type u
  fin : Fintype V
  G : V → V → Prop

attribute [instance] Graph.fin
variable {q : Graph.{u}} {b k : ℕ}

def Graph.size (q : Graph) := Fintype.card q.V + arcCount q.G

def Graph.induce (q : Graph) (A : Finset q.V) : Graph :=
  ⟨A,inferInstance,fun u v => q.G u v⟩

def Graph.Yes (q : Graph) (k : ℕ) : Prop := ∃ X : Finset q.V, X.card ≤ k ∧ FVS q.G X

variable {A B S X : Finset q.V}

def project (A X : Finset q.V) : Finset (q.induce A).V :=
  X.subtype (· ∈ A)

def promote (A : Finset q.V) (X : Finset (q.induce A).V) : Finset q.V :=
  X.map (Function.Embedding.subtype (· ∈ A))

theorem project_sub (A X : Finset q.V) : promote A (project A X) ⊆ X := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
  exact mem_subtype.mp hu

theorem promote_sub {Y : Finset (q.induce A).V} : promote A Y ⊆ A := by
  intro v hv
  obtain ⟨u,_,rfl⟩ := mem_map.mp hv
  exact u.property

@[simp] theorem promote_card (Y : Finset (q.induce A).V) : (promote A Y).card = Y.card :=
  card_map _

theorem project_card (A X : Finset q.V) : (project A X).card ≤ X.card := by
  simpa using card_le_card (project_sub A X)

theorem project_solution (A : Finset q.V) (h : FVS q.G X) :
    FVS (q.induce A).G (project A X) := by
  intro v p
  apply h v.val
  exact Relation.TransGen.lift (p := fun u v => u ∉ X ∧ q.G u v ∧ v ∉ X)
    (r := fun u v : A => u ∉ project A X ∧ q.G u v ∧ v ∉ project A X)
    Subtype.val (fun _ _ e => ⟨fun hh => e.1 (mem_subtype.mpr hh),e.2.1,
      fun hh => e.2.2 (mem_subtype.mpr hh)⟩) _ _ p

theorem promoted_solution {Y : Finset (q.induce A).V} (h : FVS (q.induce A).G Y)
    (hy : promote A Y ⊆ X) : FVS (q.induce A).G (project A X) :=
  h.mono (fun _ hu => mem_subtype.mpr (hy (mem_map_of_mem _ hu)))

/-- Tells which of the two blocks contains every cyclic SCC. -/
def Blocks (q : Graph) (S A B : Finset q.V) : Prop :=
  Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
    ∀ u v, Pos q.G S u v → Pos q.G S v u → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)

private theorem local_walk {u v : q.V} (p : Pos q.G X u v) (hs : S ⊆ X) (hu : u ∈ A)
    (inside : ∀ w, Pos q.G S u w → Pos q.G S w u → w ∈ A) (back : Pos q.G S v u) :
    ∃ hv : v ∈ A, Pos (q.induce A).G (project A X) ⟨u,hu⟩ ⟨v,hv⟩ := by
  induction p with
  | @single v e =>
    have pp : Pos q.G X u v := .single e
    exact ⟨inside v (pp.mono hs) back,.single
      ⟨fun h => e.1 (mem_subtype.mp h),e.2.1,fun h => e.2.2 (mem_subtype.mp h)⟩⟩
  | @tail a b p e ih =>
    have pe : Pos q.G X a b := .single e
    obtain ⟨ha,hp⟩ := ih ((pe.mono hs).trans back)
    exact ⟨inside b (Pos.mono (Pos.trans p pe) hs) back,.tail hp
      ⟨fun h => e.1 (mem_subtype.mp h),e.2.1,fun h => e.2.2 (mem_subtype.mp h)⟩⟩

theorem combine (hh : Blocks q S A B) (hs : S ⊆ X)
    (ha : FVS (q.induce A).G (project A X)) (hb : FVS (q.induce B).G (project B X)) :
    FVS q.G X := by
  intro u p
  have hp := p.mono hs
  rcases hh.2.2.2 u u hp hp with h | h
  · obtain ⟨_,h'⟩ := local_walk p hs h.1 (fun w pw wp =>
      (hh.2.2.2 u w pw wp).elim And.right
        (fun h' => False.elim (disjoint_left.mp hh.1 h.1 h'.1))) hp
    exact ha _ h'
  · obtain ⟨_,h'⟩ := local_walk p hs h.1 (fun w pw wp =>
      (hh.2.2.2 u w pw wp).elim
        (fun h' => False.elim (disjoint_left.mp hh.1 h'.1 h.1)) And.right) hp
    exact hb _ h'

private theorem restrict_remove (ha : Disjoint A S) (h : FVS q.G (S ∪ X)) :
    FVS (q.induce A).G (project A X) := by
  apply (project_solution A h).mono
  intro v hv
  exact mem_subtype.mpr ((mem_union.mp (mem_subtype.mp hv)).resolve_left
    (disjoint_left.mp ha v.property))

private theorem strict_budget (hd : Disjoint A B) (hb : ¬ FVS (q.induce B).G ∅)
    (h : FVS q.G X) : (project A X).card < X.card := by
  have hs : promote A (project A X) ⊂ X := by
    refine ⟨project_sub _ _,?_⟩
    intro hx
    apply hb
    apply (project_solution B h).mono
    intro u hu
    exact False.elim (disjoint_left.mp hd (promote_sub (hx (mem_subtype.mp hu))) u.property)
  simpa using card_lt_card hs

private def localArcs (q : Graph) (A : Finset q.V) :=
  univ.filter fun e : q.V × q.V => q.G e.1 e.2 ∧ e.1 ∈ A ∧ e.2 ∈ A

private theorem subarcs (A : Finset q.V) :
    arcCount (q.induce A).G ≤ (localArcs q A).card := by
  apply card_le_card_of_injOn (fun p : A × A => (p.1.val,p.2.val))
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2,p.1.property,p.2.property⟩
  · intro x _ y _ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

theorem child_size (hd : Disjoint A B) :
    (q.induce A).size + (q.induce B).size ≤ q.size := by
  have ho : Disjoint (localArcs q A) (localArcs q B) :=
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp hd (mem_filter.mp hx).2.2.1
      (mem_filter.mp hy).2.2.1
  have hm : (localArcs q A ∪ localArcs q B).card ≤ arcCount q.G := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp hx).elim
      (fun h => (mem_filter.mp h).2.1) (fun h => (mem_filter.mp h).2.1)⟩
  rw [card_union_of_disjoint ho] at hm
  have hn := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint hd] at hn
  have cn (D : Finset q.V) : Fintype.card (q.induce D).V = D.card := Fintype.card_coe _
  rw [Graph.size,Graph.size,Graph.size,cn,cn]
  have := Nat.add_le_add (subarcs A) (subarcs B)
  omega

structure Plan (q : Graph) where
  S : Finset q.V
  A : Finset q.V
  B : Finset q.V
  budget : ℕ

abbrev Plan.left (p : Plan q) := q.induce p.A
abbrev Plan.right (p : Plan q) := q.induce p.B

/-- With unchanged budget the cyclic blocks occupy at most half the input.
At reduced budget either two cyclic blocks each force a deletion, or the
last case of the structural lemma gives a smaller solution after removing S.
An acyclic remainder uses two empty blocks. -/
def Good (q : Graph) (k : ℕ) (p : Plan q) : Prop :=
  p.S.card ≤ 4*(k+1)^2 ∧ Blocks q p.S p.A p.B ∧
    ((p.budget = k ∧ 2 * (p.left.size + p.right.size) ≤ q.size) ∨
    (p.budget+1 = k ∧
      ((¬ FVS p.left.G ∅ ∧ ¬ FVS p.right.G ∅) ∨
       (q.Yes k → ∃ X : Finset q.V, X.card ≤ p.budget ∧ FVS q.G (p.S ∪ X)))))

theorem children_yes {p : Plan q} (h : Good q k p) (hy : q.Yes k) :
    p.left.Yes p.budget ∧ p.right.Yes p.budget := by
  rcases h.2.2 with ⟨he,_⟩ | ⟨he,⟨hl,hr⟩ | hd⟩
  · obtain ⟨X,hx,hf⟩ := hy
    have h' := hx.trans he.ge
    exact ⟨⟨_,(project_card p.A X).trans h',project_solution _ hf⟩,
      ⟨_,(project_card p.B X).trans h',project_solution _ hf⟩⟩
  · obtain ⟨X,hx,hf⟩ := hy
    have hl' := strict_budget h.2.1.1 hr hf
    have hr' := strict_budget h.2.1.1.symm hl hf
    exact ⟨⟨project p.A X,by omega,project_solution _ hf⟩,
      ⟨project p.B X,by omega,project_solution _ hf⟩⟩
  · obtain ⟨X,hx,hf⟩ := hd hy
    exact ⟨⟨_,(project_card p.A X).trans hx,restrict_remove h.2.1.2.1 hf⟩,
      ⟨_,(project_card p.B X).trans hx,restrict_remove h.2.1.2.2.1 hf⟩⟩

/-- This is the graph-local input, specialized from the structural lemma.
No output solution or bound for the recursive solver occurs in it. -/
abbrev Split := (q : Graph.{u}) → ℕ → Option (Plan q)

def Structural (split : Split.{u}) : Prop :=
  ∀ q k, 0 < q.size →
    (split q k = none → ¬ q.Yes k) ∧ (∀ p, split q k = some p → Good q k p)

def unit (a c k n : ℕ) := (k+1)^2 * (2 * psi a c k * n)
def fee (k n : ℕ) := (k+1)^3 * n

private theorem fee_le (a c k n : ℕ) : fee k n ≤ unit a c k n := by
  have hg : k+1 ≤ 2 * psi a c k := by
    have := psi_ge a c k
    have hp : 0 < psi a c k := Nat.pow_pos (by decide)
    omega
  unfold fee unit
  rw [show (k+1)^3 = (k+1)^2*(k+1) from pow_succ _ _,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg)

/-- Both smaller budgets and half-size instances leave half of the
available work for the current call. -/
theorem child_cost {p : Plan q} (a c : ℕ) (h : Good q k p) :
    2 * (unit a c p.budget p.left.size + unit a c p.budget p.right.size) ≤
      unit a c k q.size := by
  have ht : p.left.size + p.right.size ≤ q.size := child_size h.2.1.1
  unfold unit
  rw [← mul_add,← mul_add]
  rcases h.2.2 with ⟨he,half⟩ | ⟨he,_⟩
  · rw [he,mul_left_comm,mul_left_comm 2 (2*psi a c k)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ half)
  · rw [← he,mul_left_comm,← mul_assoc 2 (2*psi a c p.budget)]
    have hψ : 2 * (2 * psi a c p.budget) ≤ 2 * psi a c (p.budget+1) :=
      Nat.mul_le_mul_left _ (psi_doubles a c p.budget)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) 2) (Nat.mul_le_mul hψ ht)

def merge (a c k : ℕ) (p : Plan q)
    (l : Run p.left.V) (r : Run p.right.V) : Run q.V :=
  match l.out, r.out with
  | some Y, some Z =>
    oracle disjointSolver a c q.G (p.S ∪ promote p.A Y ∪ promote p.B Z) k
  | _,_ => ⟨none,0⟩

private theorem impossible (h : ¬ q.Yes k) :
    Minimum q.G k ⟨none,0⟩ := by
  exact ⟨⟨fun _ e => by contradiction,fun _ X hx hf => h ⟨X,hx,hf⟩⟩,
    fun _ e => by contradiction⟩

theorem merge_spec {p : Plan q} {l : Run p.left.V} {r : Run p.right.V}
    (a c : ℕ) (h : Good q k p) (hl : Minimum p.left.G p.budget l)
    (hr : Minimum p.right.G p.budget r) :
    Minimum q.G k (merge a c k p l r) ∧
      (merge a c k p l r).work ≤ 6 * unit a c k q.size := by
  cases le : l.out with
  | none =>
    have hn : ¬ q.Yes k := by
      intro hy
      obtain ⟨X,hx,hf⟩ := (children_yes h hy).1
      exact hl.1.2 le X hx hf
    simp only [merge,le]
    exact ⟨impossible hn,Nat.zero_le _⟩
  | some Y =>
    cases re : r.out with
    | none =>
      have hn : ¬ q.Yes k := by
        intro hy
        obtain ⟨X,hx,hf⟩ := (children_yes h hy).2
        exact hr.1.2 re X hx hf
      simp only [merge,le,re]
      exact ⟨impossible hn,Nat.zero_le _⟩
    | some Z =>
      let W := p.S ∪ promote p.A Y ∪ promote p.B Z
      obtain ⟨hy,hfy⟩ := hl.1.1 Y le
      obtain ⟨hz,hfz⟩ := hr.1.1 Z re
      have hw : FVS q.G W := combine h.2.1 (subset_union_left.trans subset_union_left)
        (promoted_solution hfy (subset_union_right.trans subset_union_left))
        (promoted_solution hfz subset_union_right)
      have hc : W.card ≤ 6*(k+1)^2 := by
        have hc1 := card_union_le (p.S ∪ promote p.A Y) (promote p.B Z)
        have hc2 := card_union_le p.S (promote p.A Y)
        rw [promote_card] at hc1 hc2
        have hb : p.budget ≤ k := h.2.2.elim (fun h => h.1.le)
          (fun h => (Nat.le_succ _).trans h.1.le)
        have := h.1
        have hsq : k+1 ≤ (k+1)^2 := by
          rw [sq]
          exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        unfold W
        omega
      obtain ⟨hm,ht⟩ := oracle_bound disjoint_correct a c q.G W k hw
      simp only [merge,le,re]
      refine ⟨hm,ht.trans ?_⟩
      refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)).trans_eq ?_
      unfold unit Graph.size
      ring

def search (split : Split.{u}) (a c : ℕ) :
    ℕ → (q : Graph.{u}) → ℕ → Run q.V
  | 0, _, _ => ⟨none,0⟩
  | t+1, q, k =>
    if q.size = 0 then ⟨some ∅,0⟩ else
    match split q k with
    | none => ⟨none,fee k q.size⟩
    | some p =>
      let l := search split a c t p.left p.budget
      let r := search split a c t p.right p.budget
      let z := merge a c k p l r
      ⟨z.out,fee k q.size + l.work + r.work + z.work⟩

theorem search_spec {split : Split.{u}} (hs : Structural split) (a c : ℕ)
    (t : ℕ) (q : Graph.{u}) (k : ℕ) (ht : q.size + k < t) :
    Minimum q.G k (search split a c t q k) ∧
      (search split a c t q k).work ≤ 14 * unit a c k q.size := by
  induction t generalizing q k with
  | zero => omega
  | succ t ih =>
    rw [search]
    split
    next he =>
      have hn : Fintype.card q.V = 0 := by unfold Graph.size at he; omega
      have hem := Fintype.card_eq_zero_iff.mp hn
      refine ⟨⟨⟨?_,fun h => by contradiction⟩,?_⟩,Nat.zero_le _⟩
      · intro X hx
        cases hx
        exact ⟨Nat.zero_le _,fun v => isEmptyElim v⟩
      · intro X hx Y _
        cases hx
        exact Nat.zero_le _
    next hn =>
      have h := hs q k (Nat.pos_of_ne_zero hn)
      have hf := fee_le a c k q.size
      cases he : split q k with
      | none =>
        have hm := impossible (h.1 he)
        exact ⟨hm,hf.trans (Nat.le_mul_of_pos_left _ (by decide))⟩
      | some p =>
        have hg := h.2 p he
        have hlr : p.left.size + p.budget < t ∧ p.right.size + p.budget < t := by
          have hsize : p.left.size + p.right.size ≤ q.size := child_size hg.2.1.1
          rcases hg.2.2 with ⟨heq,hhalf⟩ | ⟨heq,_⟩ <;> omega
        obtain ⟨hl,htl⟩ := ih _ _ hlr.1
        obtain ⟨hr,htr⟩ := ih _ _ hlr.2
        obtain ⟨hm,htm⟩ := merge_spec a c hg hl hr
        have hsub := child_cost a c hg
        refine ⟨hm,?_⟩
        change fee k q.size + (search split a c t p.left p.budget).work +
          (search split a c t p.right p.budget).work +
          (merge a c k p (search split a c t p.left p.budget)
            (search split a c t p.right p.budget)).work ≤ _
        omega

def solve (split : Split.{u}) (a c : ℕ) (q : Graph.{u}) (k : ℕ) :=
  search split a c (q.size+k+1) q k

theorem solve_spec {split : Split.{u}} (hs : Structural split) (a c : ℕ)
    (q : Graph.{u}) (k : ℕ) :
    Minimum q.G k (solve split a c q k) ∧
      (solve split a c q k).work ≤ fullTime a (a+2*c+7) k (Fintype.card q.V) (arcCount q.G) := by
  obtain ⟨hm,ht⟩ := search_spec hs a c _ q k (Nat.lt_succ_self _)
  refine ⟨hm,ht.trans ?_⟩
  unfold unit Graph.size
  rw [sq,mul_assoc (k+1)]
  refine (Nat.mul_le_mul_left 14 (Nat.mul_le_mul_left _ (lrs_time_le a c k _ _))).trans ?_
  unfold fullTime
  rw [← mul_assoc (k+1),← mul_assoc 14]
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul (show 14 ≤ 2^4 by decide) (Nat.mul_le_mul_right _
    (show k+1 ≤ 2^k from Nat.lt_two_pow_self))).trans ?_
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul (a+2*c) 2,Nat.add_mul (a+2*c) 7]
  omega

theorem dfvs {V : Type u} [Fintype V] {split : Split.{u}} (hs : Structural split)
    (a c : ℕ) (G : V → V → Prop) (k : ℕ) :
    let r := solve split a c ⟨V,inferInstance,G⟩ k
    Minimum G k r ∧ r.work ≤ fullTime a (a+2*c+7) k (Fintype.card V) (arcCount G) :=
  solve_spec hs a c ⟨V,inferInstance,G⟩ k

theorem dfas {V E : Type u} [Fintype V] [Fintype E] {split : Split.{u}} (hs : Structural split)
    (a c : ℕ) (tail head : E → V) (k : ℕ) :
    let g : Graph := ⟨Arcs.Node V E k,inferInstance,Arcs.subdivide tail head k⟩
    let r := projectRun (solve split a c g k)
    ArcCorrect tail head k r ∧ r.work ≤ fullTime a (a+2*c+7+2) k (Fintype.card V)
      (Fintype.card E) := by
  obtain ⟨hm,ht⟩ := dfvs hs a c (Arcs.subdivide tail head k) k
  rw [Arcs.vertex_count,arcCount,Arcs.arc_count] at ht
  exact ⟨project_correct hm.1,ht.trans (arc_time_le _ _ _ _ _)⟩

end
end DFVS.Recursive
