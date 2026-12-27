import DFVS.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Sections 2 and 6. Intersection guessing, iterative compression and the
increasing-budget search. The procedures are parameterized by the disjoint
solver. Counts concern calls to this solver. An arbitrary weight per outer
budget also allows charging an upper bound for each call.
-/

namespace DFVS.Compression

open Finset

variable {V : Type*} {G : V → V → Prop} {W I X Y : Finset V} {k : ℕ}

def remove (G : V → V → Prop) (I : Finset V) (u v : V) : Prop :=
  u ∉ I ∧ G u v ∧ v ∉ I

section Delete

variable [DecidableEq V]

theorem pos_remove {u v : V} :
    Pos (remove G I) X u v ↔ Pos G (I ∪ X) u v := by
  constructor
  · apply Relation.TransGen.mono
    intro a b h
    exact ⟨fun ha => (mem_union.mp ha).elim h.2.1.1 h.1, h.2.1.2.1,
      fun hb => (mem_union.mp hb).elim h.2.1.2.2 h.2.2⟩
  · apply Relation.TransGen.mono
    intro a b h
    exact ⟨fun ha => h.1 (mem_union_right _ ha),
      ⟨fun ha => h.1 (mem_union_left _ ha), h.2.1, fun hb => h.2.2 (mem_union_left _ hb)⟩,
      fun hb => h.2.2 (mem_union_right _ hb)⟩

theorem fvs_remove : FVS (remove G I) X ↔ FVS G (I ∪ X) :=
  forall_congr' fun _ => not_congr pos_remove

theorem reduced_known (hW : FVS G W) (hi : I ⊆ W) :
    FVS (remove G I) (W \ I) := by
  rwa [fvs_remove, union_sdiff_of_subset hi]

/-- Guess the intersection of a sought solution with the known solution. -/
theorem intersection_iff :
    (∃ X : Finset V, X.card ≤ k ∧ FVS G X) ↔
    ∃ I ⊆ W, I.card ≤ k ∧ ∃ Y : Finset V, Y.card ≤ k - I.card ∧
      Disjoint Y (W \ I) ∧ FVS (remove G I) Y := by
  constructor
  · rintro ⟨X, hx, h⟩
    have hi : X ∩ W ⊆ X := inter_subset_left
    refine ⟨X ∩ W, inter_subset_right, (card_le_card hi).trans hx, X \ (X ∩ W), ?_, ?_, ?_⟩
    · have := card_sdiff_add_card_eq_card hi
      omega
    · apply disjoint_left.mpr
      intro v hv hw
      obtain ⟨hv, hnot⟩ := mem_sdiff.mp hv
      exact hnot (mem_inter.mpr ⟨hv, (mem_sdiff.mp hw).1⟩)
    · rwa [fvs_remove, union_sdiff_of_subset hi]
  · rintro ⟨I, -, hi, Y, hy, -, h⟩
    exact ⟨I ∪ Y, (card_union_le _ _).trans (by omega), fvs_remove.mp h⟩

omit [DecidableEq V] in
theorem loop_forced (h : FVS G X) {u : V} (hu : G u u) : u ∈ X := by
  by_contra hn
  exact h u (.single ⟨hn, hu, hn⟩)

theorem preprocess (hL : ∀ v ∈ I, G v v) :
    (∃ X : Finset V, X.card ≤ k ∧ FVS G X) ↔
      I.card ≤ k ∧ ∃ Y : Finset V, Y.card ≤ k - I.card ∧ FVS (remove G I) Y := by
  constructor
  · rintro ⟨X, hx, h⟩
    have hi : I ⊆ X := fun v hv => loop_forced h (hL v hv)
    refine ⟨(card_le_card hi).trans hx, X \ I, ?_, ?_⟩
    · have := card_sdiff_add_card_eq_card hi
      omega
    · rwa [fvs_remove, union_sdiff_of_subset hi]
  · rintro ⟨hi, Y, hy, h⟩
    exact ⟨I ∪ Y, (card_union_le _ _).trans (by omega), fvs_remove.mp h⟩

end Delete

/-- A result with its accumulated charge. -/
structure Run (V : Type*) where
  out : Option (Finset V)
  work : ℕ

abbrev Solver (V : Type*) := (V → V → Prop) → Finset V → ℕ → Option (Finset V)

/-- The only solver interface required, on instances with a nonempty known FVS. -/
def DisjointCorrect (solve : Solver V) : Prop :=
  ∀ G W b, FVS G W → W.Nonempty →
    (∀ X, solve G W b = some X → X.card ≤ b ∧ Disjoint X W ∧ FVS G X) ∧
    (solve G W b = none → ∀ X : Finset V, X.card ≤ b → Disjoint X W → ¬ FVS G X)

def Correct (G : V → V → Prop) (k : ℕ) (r : Run V) : Prop :=
  (∀ X, r.out = some X → X.card ≤ k ∧ FVS G X) ∧
  (r.out = none → ∀ X : Finset V, X.card ≤ k → ¬ FVS G X)

def Minimum (G : V → V → Prop) (k : ℕ) (r : Run V) : Prop :=
  Correct G k r ∧ ∀ X, r.out = some X → ∀ Y, FVS G Y → X.card ≤ Y.card

/-- Stop at the first successful branch and count only evaluated branches. -/
private def first {α : Type*} (f : α → Run V) : List α → Run V
  | [] => ⟨none, 0⟩
  | a :: as =>
    let r := f a
    match r.out with
    | some _ => r
    | none =>
      let s := first f as
      ⟨s.out, r.work + s.work⟩

private theorem first_some {α : Type*} (f : α → Run V) {L : List α}
    (h : (first f L).out = some X) : ∃ a ∈ L, (f a).out = some X := by
  induction L with
  | nil => simp [first] at h
  | cons a L ih =>
    cases e : (f a).out with
    | some x =>
      simp only [first, e] at h
      exact ⟨a, List.mem_cons_self, e.trans h⟩
    | none =>
      obtain ⟨b, hb, he⟩ := ih (by simpa only [first, e] using h)
      exact ⟨b, List.mem_cons_of_mem _ hb, he⟩

private theorem first_none {α : Type*} (f : α → Run V) {L : List α}
    (h : (first f L).out = none) : ∀ a ∈ L, (f a).out = none := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases e : (f a).out with
    | some _ => simp [first, e] at h
    | none =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact e
      · exact ih (by simpa only [first, e] using h) b hb

private theorem first_bound {α : Type*} (f : α → Run V) (L : List α) (t : ℕ)
    (h : ∀ a, (f a).work ≤ t) : (first f L).work ≤ L.length * t := by
  induction L with
  | nil => simp [first]
  | cons a L ih =>
    cases e : (f a).out <;>
      simp only [first, e, List.length_cons, Nat.add_mul, one_mul] <;>
      have := h a <;> omega

section Solve

variable [LinearOrder V] {solve : Solver V} {t : ℕ}

/-- The order only specifies a deterministic enumeration. -/
def guesses (W : Finset V) : List (Finset V) :=
  (W.sort (· ≤ ·)).sublists.map List.toFinset

@[simp] theorem guesses_length (W : Finset V) : (guesses W).length = 2 ^ W.card := by
  simp [guesses, List.length_sublists]

theorem mem_guesses : I ∈ guesses W ↔ I ⊆ W := by
  constructor
  · intro h v hv
    obtain ⟨L, hl, rfl⟩ := List.mem_map.mp h
    exact (mem_sort (· ≤ ·)).mp ((List.mem_sublists.mp hl).subset (List.mem_toFinset.mp hv))
  · intro h
    refine List.mem_map.mpr ⟨(W.sort (· ≤ ·)).filter (· ∈ I),
      List.mem_sublists.mpr List.filter_sublist, ?_⟩
    ext v
    simp only [List.mem_toFinset, List.mem_filter, mem_sort, decide_eq_true_eq]
    exact ⟨And.right, fun hv => ⟨h hv, hv⟩⟩

/-- A disjoint call is made only when the guess fits the budget and
a terminal remains. The known solution I suffices when W ∖ I is empty. -/
def branch (solve : Solver V) (G : V → V → Prop) (W : Finset V) (k t : ℕ)
    (I : Finset V) : Run V :=
  if I.card ≤ k then
    if W \ I = ∅ then ⟨some I, 0⟩
    else ⟨(solve (remove G I) (W \ I) (k - I.card)).map (I ∪ ·), t⟩
  else ⟨none, 0⟩

def compress (solve : Solver V) (G : V → V → Prop) (W : Finset V) (k t : ℕ) : Run V :=
  first (branch solve G W k t) (guesses W)

theorem compress_bound :
    (compress solve G W k t).work ≤ 2 ^ W.card * t := by
  rw [← guesses_length]
  apply first_bound
  intro I
  unfold branch
  split
  · split <;> simp
  · simp

theorem compress_correct (hs : DisjointCorrect solve) (hW : FVS G W) :
    Correct G k (compress solve G W k t) := by
  constructor
  · intro X hx
    obtain ⟨I, hi, hout⟩ := first_some _ hx
    have hI := reduced_known hW (mem_guesses.mp hi)
    unfold branch at hout
    split at hout
    next hk =>
      split at hout
      next he =>
        simp only [Option.some.injEq] at hout
        subst X
        rw [he, fvs_remove, union_empty] at hI
        exact ⟨hk, hI⟩
      next he =>
        obtain ⟨Y, hy, rfl⟩ := Option.map_eq_some_iff.mp hout
        obtain ⟨hb, -, hf⟩ := (hs _ _ _ hI (nonempty_iff_ne_empty.mpr he)).1 _ hy
        exact ⟨(card_union_le _ _).trans (by omega), fvs_remove.mp hf⟩
    next => contradiction
  · intro hn X hx h
    obtain ⟨I, hi, hi', Y, hy, hd, hf⟩ := (intersection_iff (W := W)).mp ⟨X, hx, h⟩
    have hout := first_none _ hn I (mem_guesses.mpr hi)
    simp only [branch, if_pos hi'] at hout
    split at hout
    next => contradiction
    next he =>
      have hI := reduced_known hW hi
      exact (hs _ _ _ hI (nonempty_iff_ne_empty.mpr he)).2
        (Option.map_eq_none_iff.mp hout) Y hy hd hf


/-- Restore a vertex. Compress only when adding it would exceed the budget. -/
private def restore (solve : Solver V) (G : V → V → Prop) (k t : ℕ) (v : V)
    (X : Finset V) : Run V :=
  if (insert v X).card ≤ k then ⟨some (insert v X), 0⟩
  else compress solve G (insert v X) k t

private theorem restore_correct (hs : DisjointCorrect solve) {v : V}
    (h : FVS (remove G {v}) X) : Correct G k (restore solve G k t v X) := by
  rw [fvs_remove, singleton_union] at h
  unfold restore
  split
  next hk =>
    constructor
    · intro Y he
      cases he
      exact ⟨hk, h⟩
    · intro he
      contradiction
  next => exact compress_correct hs h

private theorem restore_bound {v : V} (hx : X.card ≤ k) :
    (restore solve G k t v X).work ≤ 2 ^ (k+1) * t := by
  unfold restore
  split
  · exact Nat.zero_le _
  · exact compress_bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide) ((card_insert_le _ _).trans (Nat.succ_le_succ hx))))

/-- Start from the acyclic graph with the list of known deletions removed.
Unwind the recursion by restoring each vertex exactly once. -/
def insertAll (solve : Solver V) (k t : ℕ) (G : V → V → Prop) : List V → Run V
  | [] => ⟨some ∅, 0⟩
  | v :: L =>
    let r := insertAll solve k t (remove G {v}) L
    match r.out with
    | none => r
    | some X =>
      let s := restore solve G k t v X
      ⟨s.out, r.work + s.work⟩

theorem insertAll_correct (hs : DisjointCorrect solve) {L : List V}
    (h : FVS G L.toFinset) : Correct G k (insertAll solve k t G L) := by
  induction L generalizing G with
  | nil =>
    rw [List.toFinset_nil] at h
    constructor
    · intro X hx
      cases hx
      exact ⟨Nat.zero_le _, h⟩
    · intro he
      contradiction
  | cons v L ih =>
    rw [List.toFinset_cons, insert_eq, ← fvs_remove] at h
    have hr := ih h
    cases e : (insertAll solve k t (remove G {v}) L).out with
    | none =>
      simp only [insertAll, e, Correct]
      refine ⟨by simp, fun _ X hx hf => hr.2 e X hx ?_⟩
      exact fvs_remove.mpr (hf.mono subset_union_right)
    | some X =>
      simp only [insertAll, e]
      exact restore_correct hs (hr.1 X e).2

/-- At most one compression per inserted vertex, at most 2^(k+1)
intersection guesses per compression. Set t=1 to count disjoint calls. -/
theorem insertAll_bound (hs : DisjointCorrect solve) {L : List V}
    (h : FVS G L.toFinset) :
    (insertAll solve k t G L).work ≤ L.length * (2 ^ (k+1) * t) := by
  induction L generalizing G with
  | nil => simp [insertAll]
  | cons v L ih =>
    rw [List.toFinset_cons, insert_eq, ← fvs_remove] at h
    have hi := ih h
    rw [List.length_cons, Nat.add_mul, one_mul]
    cases e : (insertAll solve k t (remove G {v}) L).out with
    | none =>
      simp only [insertAll, e]
      exact hi.trans (Nat.le_add_right _ _)
    | some X =>
      simp only [insertAll, e]
      exact Nat.add_le_add hi (restore_bound ((insertAll_correct hs h).1 X e).1)

/-- Increasing-budget search. A successful smaller budget stops the search. -/
def least (solve : Solver V) (G : V → V → Prop) (L : List V) (charge : ℕ → ℕ) :
    ℕ → Run V
  | 0 => insertAll solve 0 (charge 0) G L
  | k+1 =>
    let r := least solve G L charge k
    match r.out with
    | some _ => r
    | none =>
      let s := insertAll solve (k+1) (charge (k+1)) G L
      ⟨s.out, r.work + s.work⟩

variable {charge : ℕ → ℕ}

theorem least_correct (hs : DisjointCorrect solve) {L : List V} (h : FVS G L.toFinset) :
    Minimum G k (least solve G L charge k) := by
  induction k with
  | zero =>
    have h0 : Correct G 0 (least solve G L charge 0) := insertAll_correct hs h
    exact ⟨h0, fun X he _ _ => (h0.1 X he).1.trans (Nat.zero_le _)⟩
  | succ k ih =>
    cases e : (least solve G L charge k).out with
    | some X =>
      simp only [least, e]
      exact ⟨⟨fun Y he => ⟨(ih.1.1 Y he).1.trans (Nat.le_succ _), (ih.1.1 Y he).2⟩,
        fun hn => by rw [e] at hn; contradiction⟩, ih.2⟩
    | none =>
      simp only [least, e]
      have h' := insertAll_correct (k := k+1) (t := charge (k+1)) hs h
      refine ⟨h', ?_⟩
      intro X hx Y hy
      have hn : ¬ Y.card ≤ k := fun hle => ih.1.2 e Y hle hy
      exact (h'.1 X hx).1.trans (Nat.lt_of_not_ge hn)

theorem least_bound (hs : DisjointCorrect solve) {L : List V} (h : FVS G L.toFinset) :
    (least solve G L charge k).work ≤
      L.length * ∑ j ∈ range (k+1), 2 ^ (j+1) * charge j := by
  induction k with
  | zero =>
    rw [sum_range_succ, sum_range_zero, zero_add]
    exact insertAll_bound hs h
  | succ k ih =>
    rw [sum_range_succ, Nat.mul_add]
    cases e : (least solve G L charge k).out with
    | some X =>
      simp only [least, e]
      exact ih.trans (Nat.le_add_right _ _)
    | none =>
      simp only [least, e]
      exact Nat.add_le_add ih (insertAll_bound hs h)

/-- The compression routine needed by Theorem 3. The empty known solution
already certifies acyclicity, so no budgets are tried in this case. -/
def minimum (solve : Solver V) (G : V → V → Prop) (W : Finset V)
    (charge : ℕ → ℕ) (k : ℕ) : Run V :=
  if W = ∅ then ⟨some ∅, 0⟩ else least solve G (W.sort (· ≤ ·)) charge k

theorem minimum_correct (hs : DisjointCorrect solve) (hW : FVS G W) :
    Minimum G k (minimum solve G W charge k) := by
  unfold minimum
  split
  next he =>
    subst W
    refine ⟨⟨?_, fun hn => by contradiction⟩, ?_⟩
    · intro X hx
      cases hx
      exact ⟨Nat.zero_le _, hW⟩
    · intro X hx Y _
      cases hx
      exact Nat.zero_le _
  next => exact least_correct hs (by simpa)

theorem minimum_bound (hs : DisjointCorrect solve) (hW : FVS G W) :
    (minimum solve G W charge k).work ≤
      W.card * ∑ j ∈ range (k+1), 2 ^ (j+1) * charge j := by
  unfold minimum
  split
  · exact Nat.zero_le _
  · simpa using least_bound (k := k) (charge := charge) (L := W.sort (· ≤ ·)) hs
      (show FVS G _ from by simpa)

/-- A direct full-graph solver using all vertices as the known FVS.
For linear input dependence see the recursive solver in DFVS.Full. -/
theorem solve_all [Fintype V] (hs : DisjointCorrect solve) :
    Minimum G k (minimum solve G univ charge k) :=
  minimum_correct hs (fun v p => p.left (mem_univ v))

end Solve
end DFVS.Compression
