import DFVS.Augment

/-!
# Capped integral flow and the farthest minimum-cut side

The residual traversal follows forward arcs with unused capacity and
reverse arcs with positive flow. Each augmenting path visits distinct vertices and
sends one unit. The cut invariant below tracks every source–sink cut at
once. A failed search returns exactly the vertices unable to reach the sink.
-/
open Finset Relation

namespace DFVS.Flow.Network

universe u
variable {N E : Type u} {g : Network N E} {f f' f'' : E → ℕ}
  {x y s t : N} {A : Finset N} {e : E}

variable [DecidableEq N] [DecidableEq E] [Fintype E]
variable {k : ℕ}

omit [DecidableEq E] in
private theorem closed_step (h : g.residual f A = 0) (hx : x ∈ A) (ha : g.Arc f x y) :
    y ∈ A := by
  by_contra hy
  obtain ⟨e,he⟩ := ha
  have hr : g.remaining f A e = 0 := (sum_eq_zero_iff.mp h) e (mem_univ _)
  rcases he with ⟨rfl,rfl,hc⟩|⟨rfl,rfl,hc⟩ <;> simp [remaining,hx,hy] at hr <;> omega

variable [Fintype N]
open scoped Classical

def reverse (g : Network N E) : Network N E :=
  ⟨g.dst,g.src,g.head,g.tail,g.cap⟩

omit [Fintype N] [Fintype E] [DecidableEq E] [DecidableEq N] in
theorem reverse_can : g.reverse.Can f x y ↔ g.Can f y x := by
  have he : g.reverse.Arc f = Function.swap (g.Arc f) := by
    funext a b
    simp only [reverse,Arc,Function.swap]
    exact propext (exists_congr fun e => by tauto)
  unfold Can
  rw [he, reflTransGen_swap]

/-- The complement of a single reverse search from the sink. -/
noncomputable def far (g : Network N E) (f : E → ℕ) : Finset N :=
  univ \ (Explore.traverse g.reverse f).1.seen

@[simp] theorem mem_far : x ∈ g.far f ↔ ¬ g.Can f x g.dst := by
  simp only [far,mem_sdiff,mem_univ,true_and,(Explore.traverse_spec g.reverse f).2.1,
    reverse_can]
  rfl

private theorem residual_far (g : Network N E) (f : E → ℕ) :
    g.residual f (g.far f) = 0 := by
  apply sum_eq_zero
  intro e _
  unfold remaining
  split
  · rename_i h
    apply Nat.sub_eq_zero_of_le
    by_contra! hlt
    have hy := not_not.mp (mt mem_far.mpr h.2)
    exact mem_far.mp h.1 (hy.head ⟨e,Or.inl ⟨rfl,rfl,hlt⟩⟩)
  split
  · rename_i h
    by_contra! hne
    have hy := not_not.mp (mt mem_far.mpr h.2)
    exact mem_far.mp h.1 (hy.head ⟨e,Or.inr ⟨rfl,rfl,Nat.pos_of_ne_zero hne⟩⟩)
  · rfl

private theorem subset_far (h : g.residual f A = 0) (hd : g.dst ∉ A) : A ⊆ g.far f := by
  have hclosed {u v} (hu : u ∈ A) (hp : g.Can f u v) : v ∈ A := by
    induction hp with
    | refl => exact hu
    | tail _ ha ih => exact closed_step h ih ha
  exact fun _ hx => mem_far.mpr fun hp => hd (hclosed hx hp)

/-- Correctness of the two possible search results. -/
def Answer (g : Network N E) (p : ℕ) (result : Option (Finset N)) : Prop :=
  (result = none → ∀ X, g.Side X → g.cut X ≤ p → False) ∧
    (∀ A, result = some A → g.Side A ∧ g.cut A ≤ p ∧
      (∀ X, g.Side X → g.cut A ≤ g.cut X) ∧
      ∀ X, g.Side X → g.cut X ≤ g.cut A → X ⊆ A)

private theorem answer_far (h : g.Feasible f k) (hn : ¬ g.Can f g.src g.dst)
    {p : ℕ} (hk : k ≤ p) : g.Answer p (some (g.far f)) := by
  have side : g.Side (g.far f) := ⟨mem_far.mpr hn, fun hm => mem_far.mp hm .refl⟩
  have hv := h.2 _ side
  rw [residual_far,zero_add] at hv
  refine ⟨by simp, fun A he => ?_⟩
  have heq := Option.some.inj he
  subst A
  refine ⟨side,hv.le.trans hk,fun _ hx => hv.le.trans (h.lower hx),?_⟩
  intro X hx hc
  apply subset_far _ hx.2
  rw [hv,h.2 X hx] at hc
  omega

/-- Use the path delivered by the traversal, including its flow updates. -/
noncomputable def send (_ : g.Can f g.src g.dst) : E → ℕ :=
  (g.augment f).1.getD f

omit [Fintype N] in
theorem send_path (h : g.Can f g.src g.dst) :
    ∃ A, g.Path f g.src g.dst (send h) A := by
  unfold send
  cases he : (g.augment f).1 with
  | none => exact (augment_none.mp he h).elim
  | some q => exact augment_path he

omit [Fintype N] in
theorem send_spec (h : g.Can f g.src g.dst) (hf : g.Feasible f k) :
    g.Feasible (send h) (k+1) := by
  obtain ⟨_,hp⟩ := send_path h
  exact hf.augment hp

/-- The residual branch test is decided by the same search as send. -/
noncomputable instance decideCanSend (g : Network N E) (f : E → ℕ) :
    Decidable (g.Can f g.src g.dst) :=
  decidable_of_iff ((g.augment f).1 ≠ none) (by rw [Ne, augment_none,not_not])

/-- Execute at most m augmentations, keeping a count of the residual searches.
Once fuel runs out a final successful search certifies a cut lower bound. -/
noncomputable def execute (g : Network N E) : ℕ → (E → ℕ) → Option (Finset N) × ℕ
  | 0, f => (if g.Can f g.src g.dst then none else some (g.far f), 1)
  | m+1, f => if h : g.Can f g.src g.dst then
      let r := g.execute m (send h)
      (r.1, r.2 + 1)
    else (some (g.far f), 1)

private theorem execute_bound (g : Network N E) (m : ℕ) (f : E → ℕ) :
    (g.execute m f).2 ≤ m+1 := by
  induction m generalizing f with
  | zero => rw [execute]
  | succ m ih =>
    rw [execute]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.succ_pos _

private theorem execute_spec (h : g.Feasible f k) (m : ℕ) :
    g.Answer (k+m) (g.execute m f).1 := by
  induction m generalizing k f with
  | zero =>
    rw [execute,add_zero]
    by_cases hp : g.Can f g.src g.dst
    · rw [if_pos hp]
      refine ⟨fun _ _ hx hc => ?_,by simp⟩
      have := (send_spec hp h).lower hx
      omega
    · rw [if_neg hp]
      exact answer_far h hp le_rfl
  | succ m ih =>
    rw [execute]
    split
    · rename_i hp
      rw [show k + (m+1) = (k+1) + m by omega]
      exact ih (send_spec hp h)
    · exact answer_far h (by assumption) (Nat.le_add_right ..)

/-- A capped augmentation loop keeps the final assignment when it has
blocked all residual paths. Failure means that one more augmentation is
possible. We record both the number of tests and their individual visits. -/
structure Capped (E : Type u) where
  final : Option (E → ℕ)
  tests : ℕ
  visits : ℕ

noncomputable def capped (g : Network N E) : ℕ → (E → ℕ) → Capped E
  | 0, f =>
    let a := g.augment f
    ⟨if a.1.isSome then none else some f, 1, a.2⟩
  | m+1, f =>
    let a := g.augment f
    match a.1 with
    | none => ⟨some f, 1, a.2⟩
    | some f' =>
      let z := g.capped m f'
      ⟨z.final,z.tests+1,a.2+z.visits⟩

theorem capped_spec (g : Network N E) (m : ℕ) (f : E → ℕ) :
    (g.capped m f).final.map g.far = (g.execute m f).1 ∧
    (g.capped m f).tests = (g.execute m f).2 ∧
    (g.capped m f).visits ≤ (g.capped m f).tests * (Fintype.card N + 2*Fintype.card E) := by
  induction m generalizing f with
  | zero =>
    rw [capped,execute]
    cases he : (g.augment f).1 with
    | none =>
      simp [augment_none.mp he,g.augment_visits f]
    | some f' =>
      have hp : g.Can f g.src g.dst := by
        by_contra hn
        rw [augment_none.mpr hn] at he
        contradiction
      simp [hp,g.augment_visits f]
  | succ m ih =>
    rw [capped,execute]
    cases he : (g.augment f).1 with
    | none =>
      rw [dif_neg (augment_none.mp he)]
      simp [g.augment_visits f]
    | some f' =>
      have hp : g.Can f g.src g.dst := by
        by_contra hn
        rw [augment_none.mpr hn] at he
        contradiction
      have hs : send hp = f' := by simp [send,he]
      rw [dif_pos hp,hs]
      obtain ⟨h₁,h₂,h₃⟩ := ih f'
      simp only
      refine ⟨h₁,congrArg Nat.succ h₂,?_⟩
      rw [Nat.succ_mul,add_comm]
      exact Nat.add_le_add h₃ (g.augment_visits f)

/-- Test and update using a fixed incidence table. -/
noncomputable def augmentWith (g : Network N E) (tab : Explore.Rows N E) (f : E → ℕ) :
    Option (E → ℕ) × ℕ :=
  let r := Explore.traverseWith g tab f
  (if g.dst ∈ r.1.seen then some (r.1.flow g.dst) else none, r.1.seen.card + r.2)

noncomputable def cappedWith (g : Network N E) (tab : Explore.Rows N E) : ℕ → (E → ℕ) → Capped E
  | 0, f =>
    let a := g.augmentWith tab f
    ⟨if a.1.isSome then none else some f, 1, a.2⟩
  | m+1, f =>
    let a := g.augmentWith tab f
    match a.1 with
    | none => ⟨some f, 1, a.2⟩
    | some f' =>
      let z := g.cappedWith tab m f'
      ⟨z.final,z.tests+1,a.2+z.visits⟩

omit [Fintype N] in
theorem cappedWith_eq (g : Network N E) (m : ℕ) (f : E → ℕ) :
    g.cappedWith (Explore.rows g).1 m f = g.capped m f := by
  have he (z : E → ℕ) : g.augmentWith (Explore.rows g).1 z = g.augment z := by
    simp only [augmentWith,Explore.traverse_rows,augment]
  induction m generalizing f with
  | zero => simp only [cappedWith,capped,he]
  | succ m ih => simp only [cappedWith,capped,he,ih]

noncomputable def farWithRows (g : Network N E) (f : E → ℕ) : Finset N :=
  let tab := (Explore.rows g.reverse).1
  univ \ (Explore.traverseWith g.reverse tab f).1.seen

theorem farWithRows_eq (g : Network N E) : g.farWithRows = g.far := by
  funext f
  simp only [farWithRows,Explore.traverse_rows,far]

/-- One forward table suffices for every test of the capped loop. The
network charge allows the two incidence tables, the nodes and the wires
even when the reverse search is skipped. -/
theorem indexed_cost (g : Network N E) (m : ℕ) (f : E → ℕ) :
    let z := g.cappedWith (Explore.rows g).1 m f
    let d := Fintype.card N
    let w := Fintype.card E
    d + w + (Explore.rows g).2 + (Explore.rows g.reverse).2 + z.visits ≤
      (z.tests + 3) * (d + 2*w) := by
  simp only [cappedWith_eq,Explore.rows_count]
  rw [add_mul]
  have := (capped_spec g m f).2.2
  omega

/-- Farthest minimum cut capped at budget p. -/
noncomputable def query (g : Network N E) (p : ℕ) : Option (Finset N) :=
  (g.capped p (fun _ => 0)).final.map g.far

noncomputable def calls (g : Network N E) (p : ℕ) : ℕ :=
  (g.capped p (fun _ => 0)).tests

theorem calls_le (g : Network N E) (p : ℕ) : g.calls p ≤ p+1 :=
  (capped_spec g p _).2.1.trans_le (execute_bound g p _)

theorem query_spec (g : Network N E) (p : ℕ) (_hne : g.src ≠ g.dst) :
    (g.query p = none → ∀ X, g.Side X → g.cut X ≤ p → False) ∧
    (∀ A, g.query p = some A → g.Side A ∧ g.cut A ≤ p ∧
      (∀ X, g.Side X → g.cut A ≤ g.cut X) ∧
      ∀ X, g.Side X → g.cut X ≤ g.cut A → X ⊆ A) := by
  rw [query,(capped_spec g p _).1]
  simpa only [Nat.zero_add, Answer] using execute_spec (zero_feasible g) p

end DFVS.Flow.Network
