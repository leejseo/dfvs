import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Strongly connected components by two depth-first forests

The first forest runs on the transpose. When a vertex finishes it goes on
the front of a list. A suffix of that list has a useful path property:
its first vertex can return from every vertex reachable inside the suffix
in the original graph. The second forest runs on the original graph in
list order, assigning the index of each root to all vertices it discovers.
Both passes count every tested list entry, including already marked targets.
-/

namespace DFVS.SCC
open Finset Relation Function
open scoped Classical
noncomputable section

variable {V : Type*}

private structure State (V : Type*) where
  seen : Finset V
  out : List V
  tag : V → ℕ
  tests : ℕ

private def start (V : Type*) : State V := ⟨∅, [], fun _ => 0, 0⟩

private def enter (s : State V) (k : ℕ) (x : V) : State V :=
  ⟨insert x s.seen, s.out, fun y => if y = x then k else s.tag y, s.tests + 1⟩

private def leave (s : State V) (x : V) : State V :=
  {s with out := x :: s.out}

/-- A path in the opposite direction confined to the suffix can be
returned along the graph searched by the first forest. -/
private def Ordered (G : V → V → Prop) : List V → Prop
  | [] => True
  | x :: L =>
    (∀ y, ReflTransGen (fun a b => G b a ∧ b ∈ x :: L) x y → ReflTransGen G x y) ∧
    Ordered G L

private structure Good (G : V → V → Prop) (s : State V) : Prop where
  closed : ∀ x ∈ s.out, ∀ y, G x y → y ∈ s.seen
  order : Ordered G s.out

private theorem good_start (G : V → V → Prop) : Good G (start V) :=
  ⟨by simp [start], trivial⟩

variable [Fintype V]

private def adj (G : V → V → Prop) (x : V) : List V := (univ.filter (G x)).toList

private theorem mem_adj {G : V → V → Prop} {x y : V} : y ∈ adj G x ↔ G x y := by
  simp [adj]

/-- Fuel bounds the recursion depth. A list entry costs one test even if
its target has already been seen. -/
private def visit (G : V → V → Prop) (k : ℕ) : ℕ → State V → V → State V
  | 0, s, _ => {s with tests := s.tests + 1}
  | n+1, s, x =>
    if x ∈ s.seen then {s with tests := s.tests + 1}
    else leave ((adj G x).foldl (visit G k n) (enter s k x)) x

private def toll (G : V → V → Prop) (M : Finset V) :=
  ∑ x ∈ M, (adj G x).length

private structure Spec (G : V → V → Prop) (k : ℕ) (s : State V) (L : List V)
    (t : State V) : Prop where
  good : Good G t
  ext : s.seen ⊆ t.seen
  all : ∀ x ∈ L, x ∈ t.seen
  out : ∀ y, y ∈ t.out ↔ y ∈ s.out ∨ (y ∈ t.seen ∧ y ∉ s.seen)
  path : ∀ y ∈ t.seen, y ∉ s.seen → ∃ x ∈ L, ReflTransGen G x y
  old : ∀ y ∈ s.seen, t.tag y = s.tag y
  fresh : ∀ y ∈ t.seen, y ∉ s.seen → t.tag y = k
  len : t.out.length + s.seen.card = s.out.length + t.seen.card
  bill : t.tests + toll G s.seen = s.tests + L.length + toll G t.seen

variable {G : V → V → Prop} {s t u : State V} {L : List V} {k : ℕ} {x : V}

private theorem spec_cons (a : Spec G k s [x] t) (b : Spec G k t L u) :
    Spec G k s (x :: L) u := by
  refine ⟨b.good, Subset.trans a.ext b.ext, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact b.ext (a.all _ (by simp))
    exact b.all _ h
  · intro y
    rw [b.out, a.out]
    have h₁ : y ∈ s.seen → y ∈ t.seen := fun h => a.ext h
    have h₂ : y ∈ t.seen → y ∈ u.seen := fun h => b.ext h
    tauto
  · intro y hy hn
    by_cases h : y ∈ t.seen
    · obtain ⟨z,hz,hp⟩ := a.path y h hn
      exact ⟨z, List.mem_cons.mpr (.inl (by simpa using hz)), hp⟩
    obtain ⟨z,hz,hp⟩ := b.path y hy h
    exact ⟨z, List.mem_cons.mpr (.inr hz), hp⟩
  · intro y hy
    exact (b.old _ (a.ext hy)).trans (a.old _ hy)
  · intro y hy hn
    by_cases h : y ∈ t.seen
    · exact (b.old _ h).trans (a.fresh _ h hn)
    exact b.fresh _ hy h
  · have h := a.len
    have h' := b.len
    omega
  · have h := a.bill
    have h' := b.bill
    simp only [List.length_cons, List.length_nil] at h ⊢
    omega

private theorem fold_spec (f : State V → V → State V) (n : ℕ)
    (hf : ∀ s : State V, ∀ x, Good G s → Fintype.card V ≤ s.seen.card + n →
      Spec G k s [x] (f s x))
    (h : Good G s) (hn : Fintype.card V ≤ s.seen.card + n) :
    Spec G k s L (L.foldl f s) := by
  induction L generalizing s with
  | nil =>
    exact ⟨h, Subset.rfl, by simp, by simp, by simp, by simp, fun _ a b => (b a).elim, rfl, by simp⟩
  | cons x L ih =>
    have a := hf s x h hn
    exact spec_cons a (ih a.good (hn.trans (Nat.add_le_add_right (card_le_card a.ext) n)))

private theorem spec_skip (h : Good G s) (hx : x ∈ s.seen) :
    Spec G k s [x] {s with tests := s.tests + 1} := by
  exact ⟨⟨h.closed,h.order⟩, Subset.rfl, by simp [hx], by simp, fun _ a b => (b a).elim,
    by simp, fun _ a b => (b a).elim, rfl, by simp⟩

/-- The root just finished. An opposite path in the new list cannot enter
the old list, since every arc out of an old finished vertex already had a
marked head before this call began. -/
private theorem spec_leave (h : Good G s) (hx : x ∉ s.seen)
    (a : Spec G k (enter s k x) (adj G x) t) : Spec G k s [x] (leave t x) := by
  have xt : x ∈ t.seen := a.ext (mem_insert_self _ _)
  have hp (y : V) (hy : y ∈ t.seen) (hn : y ∉ s.seen) : ReflTransGen G x y := by
    by_cases e : y = x
    · subst y
      exact .refl
    obtain ⟨z,hz,p⟩ := a.path _ hy (by simp [enter, e, hn])
    exact .head (mem_adj.mp hz) p
  have ho (y : V) : y ∈ x :: t.out ↔ y ∈ s.out ∨ (y ∈ t.seen ∧ y ∉ s.seen) := by
    rw [List.mem_cons, a.out]
    by_cases e : y = x
    · subst y
      simp [xt,hx]
    simp [enter, e]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ho, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy z he
    rcases List.mem_cons.mp hy with rfl|hy
    · exact a.all _ (mem_adj.mpr he)
    exact a.good.closed _ hy _ he
  · refine ⟨?_, a.good.order⟩
    intro y p
    suffices y ∈ t.seen ∧ y ∉ s.seen from hp y this.1 this.2
    induction p with
    | refl => exact ⟨xt,hx⟩
    | tail _ e ih =>
      exact ((ho _).mp e.2).resolve_left (fun m => ih.2 (h.closed _ m _ e.1))
  · exact Subset.trans (subset_insert _ _) a.ext
  · simpa [leave] using xt
  · exact fun y hy hn => ⟨x,by simp,hp _ hy hn⟩
  · intro y hy
    have e : y ≠ x := fun he => hx (he ▸ hy)
    exact (a.old y (mem_insert_of_mem hy)).trans (if_neg e)
  · intro y hy hn
    by_cases e : y = x
    · subst y
      exact (a.old x (mem_insert_self _ _)).trans (if_pos rfl)
    exact a.fresh _ hy (by simp [enter, e, hn])
  · have b := a.len
    simp only [leave, enter, List.length_cons, card_insert_of_notMem hx] at b ⊢
    omega
  · have b := a.bill
    simp only [leave, enter, toll, sum_insert hx, List.length_cons, List.length_nil] at b ⊢
    omega

private theorem visit_spec (k n : ℕ) (s : State V) (x : V)
    (h : Good G s) (hn : Fintype.card V ≤ s.seen.card + n) :
    Spec G k s [x] (visit G k n s x) := by
  induction n generalizing s x with
  | zero =>
    have hu : s.seen = univ := eq_of_subset_of_card_le (subset_univ _)
      (by simpa using hn)
    rw [visit]
    exact spec_skip h (by rw [hu]; exact mem_univ x)
  | succ n ih =>
    rw [visit]
    split
    · exact spec_skip h (by assumption)
    rename_i hx
    refine spec_leave h hx (fold_spec _ n ih ⟨?_, h.order⟩ ?_)
    · intro y hy z hz
      exact mem_insert_of_mem (h.closed _ hy _ hz)
    simp only [enter, card_insert_of_notMem hx]
    omega

/-- The first forest prepends each vertex when its last neighbor has
been processed. -/
private def first (G : V → V → Prop) :=
  (univ : Finset V).toList.foldl (visit (swap G) 0 (Fintype.card V)) (start V)

private theorem first_spec (G : V → V → Prop) :
    Ordered (swap G) (first G).out ∧ (∀ x, x ∈ (first G).out) ∧
    (first G).out.length = Fintype.card V ∧
    (first G).tests = Fintype.card V + toll (swap G) univ := by
  have h : Spec (swap G) 0 (start V) univ.toList (first G) :=
    fold_spec _ (Fintype.card V) (visit_spec _ _) (good_start _) (by simp [start])
  have e : (first G).seen = univ :=
    eq_univ_of_forall (fun x => h.all x (by simp))
  refine ⟨h.good.order, fun x => (h.out _).mpr (.inr ⟨by rw [e]; simp, by simp [start]⟩),
    ?_, ?_⟩
  · simpa [start, e] using h.len
  simpa [start, e, toll] using h.bill

/-- The second forest changes the tag at each root position, even when
that position is skipped. -/
private def sweep (G : V → V → Prop) : ℕ → State V → List V → State V
  | _, s, [] => s
  | k, s, x :: L => sweep G (k+1) (visit G k (Fintype.card V) s x) L

private structure Inv (G : V → V → Prop) (k : ℕ) (s : State V) (L : List V) : Prop where
  good : Good G s
  order : Ordered (swap G) L
  rest : ∀ y, y ∉ s.seen → y ∈ L
  small : ∀ y ∈ s.seen, s.tag y < k
  edge : ∀ y ∈ s.seen, ∀ z, G y z → z ∈ s.seen ∧ s.tag z ≤ s.tag y
  tied : ∀ y ∈ s.seen, ∀ z ∈ s.seen, s.tag y = s.tag z → ReflTransGen G y z

omit [Fintype V] in
private theorem back (h : Inv G k s (x :: L)) {y : V} (p : ReflTransGen G x y)
    (hn : y ∉ s.seen) : ReflTransGen G y x := by
  apply reflTransGen_swap.mp
  have r := h.order
  rw [Ordered] at r
  apply r.1 y
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    exact .tail (ih fun m => hn (h.edge _ m _ e).1) ⟨e, h.rest _ hn⟩

/-- A fresh tree lies in a single component. Old tags are smaller than
its tag, and the old marked set is closed under all outgoing edges. -/
private theorem advance (h : Inv G k s (x :: L)) (a : Spec G k s [x] t) :
    Inv G (k+1) t L := by
  have r := h.order
  rw [Ordered] at r
  have hp (y : V) (hy : y ∈ t.seen) (hn : y ∉ s.seen) : ReflTransGen G x y := by
    obtain ⟨z,hz,p⟩ := a.path _ hy hn
    simp only [List.mem_singleton] at hz
    exact hz ▸ p
  have hs (y : V) (hy : y ∈ t.seen) : t.tag y < k+1 := by
    by_cases m : y ∈ s.seen
    · rw [a.old _ m]
      exact Nat.lt_succ_of_lt (h.small _ m)
    rw [a.fresh _ hy m]
    exact Nat.lt_succ_self _
  refine ⟨a.good, r.2, ?_, hs, ?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp (h.rest y (fun m => hy (a.ext m))) with e|m
    · exact (hy (a.all _ (by simp [e]))).elim
    exact m
  · intro y hy z e
    by_cases m : y ∈ s.seen
    · obtain ⟨n,hz⟩ := h.edge _ m _ e
      exact ⟨a.ext n, by rw [a.old _ m, a.old _ n]; exact hz⟩
    have hz := a.good.closed y ((a.out y).mpr (.inr ⟨hy,m⟩)) z e
    exact ⟨hz, by rw [a.fresh _ hy m]; exact Nat.le_of_lt_succ (hs z hz)⟩
  · intro y hy z hz eq
    by_cases m : y ∈ s.seen <;> by_cases n : z ∈ s.seen
    · rw [a.old _ m, a.old _ n] at eq
      exact h.tied _ m _ n eq
    · rw [a.old _ m, a.fresh _ hz n] at eq
      exact ((h.small _ m).ne eq).elim
    · rw [a.fresh _ hy m, a.old _ n] at eq
      exact ((h.small _ n).ne eq.symm).elim
    exact (back h (hp _ hy m) m).trans (hp _ hz n)

private theorem sweep_spec (h : Inv G k s L) :
    Inv G (k + L.length) (sweep G k s L) [] ∧
    (sweep G k s L).tests + toll G s.seen =
      s.tests + L.length + toll G (sweep G k s L).seen := by
  induction L generalizing k s with
  | nil => simp [sweep,h]
  | cons x L ih =>
    have a := visit_spec k (Fintype.card V) s x h.good (Nat.le_add_left _ _)
    obtain ⟨p,c⟩ := ih (advance h a)
    rw [sweep, List.length_cons, show k + (L.length + 1) = k+1 + L.length by omega]
    refine ⟨p,?_⟩
    have b := a.bill
    simp only [List.length_cons, List.length_nil] at b
    omega

private def second (G : V → V → Prop) := sweep G 0 (start V) (first G).out

private theorem second_spec (G : V → V → Prop) :
    Inv G (Fintype.card V) (second G) [] ∧ (second G).seen = univ ∧
    (second G).tests = Fintype.card V + toll G univ := by
  obtain ⟨o,m,l,-⟩ := first_spec G
  have h : Inv G 0 (start V) (first G).out :=
    ⟨good_start _, o, fun x _ => m x, by simp [start], by simp [start], by simp [start]⟩
  obtain ⟨i,c⟩ := sweep_spec h
  rw [l,zero_add] at i
  have e : (second G).seen = univ := eq_univ_of_forall (fun x => by
    by_contra hn
    exact List.not_mem_nil (i.rest x hn))
  refine ⟨i,e,?_⟩
  unfold second at e ⊢
  rw [e] at c
  simpa [start, l, toll] using c

/-- Reverse topological SCC labels from the two DFS passes. -/
def rank (G : V → V → Prop) : V → ℕ := (second G).tag

theorem small (G : V → V → Prop) (x : V) : rank G x < Fintype.card V :=
  (second_spec G).1.small x (by rw [(second_spec G).2.1]; simp)

theorem anti (G : V → V → Prop) {x y : V} (h : ReflTransGen G x y) :
    rank G y ≤ rank G x := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih =>
    exact ((second_spec G).1.edge _ (by rw [(second_spec G).2.1]; simp) _ e).2.trans ih

theorem tied (G : V → V → Prop) {x y : V} (h : rank G x = rank G y) :
    ReflTransGen G x y :=
  (second_spec G).1.tied _ (by rw [(second_spec G).2.1]; simp)
    _ (by rw [(second_spec G).2.1]; simp) h

/-- Root and adjacency-list entries examined by the two forests. -/
def visits (G : V → V → Prop) : ℕ := (first G).tests + (second G).tests

theorem visits_eq (G : V → V → Prop) :
    visits G = 2 * (Fintype.card V + (univ.filter fun e : V × V => G e.1 e.2).card) := by
  have e : toll (swap G) univ = toll G univ := by
    simp only [toll, adj, length_toList, card_filter, swap]
    exact sum_comm
  have t : toll G univ = (univ.filter fun e : V × V => G e.1 e.2).card := by
    simp only [toll, adj, length_toList, card_filter, ← univ_product_univ, sum_product]
  rw [visits, (first_spec G).2.2.2, (second_spec G).2.2, e, t, Nat.two_mul]

end
end DFVS.SCC
