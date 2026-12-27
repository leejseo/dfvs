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

/-- Farthest minimum cut capped at budget p. -/
noncomputable def query (g : Network N E) (p : ℕ) : Option (Finset N) :=
  (g.execute p (fun _ => 0)).1

noncomputable def calls (g : Network N E) (p : ℕ) : ℕ :=
  (g.execute p (fun _ => 0)).2

theorem calls_le (g : Network N E) (p : ℕ) : g.calls p ≤ p+1 :=
  execute_bound g p _

theorem query_spec (g : Network N E) (p : ℕ) (_hne : g.src ≠ g.dst) :
    (g.query p = none → ∀ X, g.Side X → g.cut X ≤ p → False) ∧
    (∀ A, g.query p = some A → g.Side A ∧ g.cut A ≤ p ∧
      (∀ X, g.Side X → g.cut A ≤ g.cut X) ∧
      ∀ X, g.Side X → g.cut X ≤ g.cut A → X ⊆ A) := by
  simpa only [Nat.zero_add, Answer, query] using execute_spec (zero_feasible g) p

end DFVS.Flow.Network
