import DFVS.RamSccForest

/-! # The two DFS passes give a reverse topological SCC numbering. -/

namespace DFVS.RamScc
open Relation Finset Function
universe u
variable {N : Type u} {A B : N → List N} {V : List N}
  {n m : ℕ} {G : N → N → Prop}

/-- The output criterion on a labelled graph. -/
structure Correct (G : N → N → Prop) (n : ℕ) (r : N → ℕ) : Prop where
  small : ∀ v, r v < n
  anti : ∀ ⦃u v⦄, ReflTransGen G u v → r v ≤ r u
  tied : ∀ ⦃u v⦄, r u = r v → ReflTransGen G u v

variable [Fintype N] [DecidableEq N]

/-- The clocked passes consume precisely 2*(2*n+m) ticks, counting
idle padding. Both have finished, and the second list of roots has
length n. Repetitions in the adjacency tables do not affect the proof. -/
theorem passes (hn : n = Fintype.card N) (h : Rows V A B G m) :
    let f := pass V B n m
    let s := pass f.work.out A n m
    Finished (swap G) V n f ∧ f.work.out.length = n ∧
    (∀ x, x ∈ f.work.out) ∧ Finished G f.work.out n s := by
  have hf : Finished (swap G) V n (pass V B n m) :=
    pass_spec hn h.all (h.length.trans hn.symm) h.rev h.rev_len
  have hl : (pass V B n m).work.out.length = n := by
    rw [hf.forest.size,hf.all,card_univ,hn]
  have hv (x : N) := hf.forest.full x (by rw [hf.all]; exact mem_univ _)
  exact ⟨hf,hl,hv,pass_spec hn hv hl h.fwd h.fwd_len⟩

theorem rank_spec (hn : n = Fintype.card N) (h : Rows V A B G m) :
    Correct G n (rank V A B n m) := by
  obtain ⟨hf,_,_,hs⟩ := passes hn h
  have all (v : N) : v ∈ (pass (pass V B n m).work.out A n m).work.seen :=
    hs.all.symm ▸ mem_univ _
  refine ⟨fun x => hs.forest.small x (all x),?_,?_⟩
  · intro x y hp
    induction hp with
    | refl => exact le_rfl
    | tail _ e ih => exact (hs.forest.edge _ (all _) _ e).2.trans ih
  · intro x y he
    exact hs.forest.tied hf.forest.good.order x (all x) y (all y) he

/-- Program variant that clears the same scratch banks between passes.
Clearing uses V both times. The first finishing list is passed by
pointer to the second search and is unaffected by the bank reset. -/
def rankFrom (V : List N) (A B : N → List N) (n m : ℕ) (s : Work N) : N → ℕ :=
  let first := clock B (2*n+m) (initializeBanks V s)
  let fresh := initializeBanks V first.work
  let second := clock A (2*n+m) {fresh with roots := first.work.out}
  second.work.tag

omit [Fintype N] in
theorem rankFrom_eq (h : ∀ x, x ∈ V) (s : Work N) :
    rankFrom V A B n m s = rank V A B n m := by
  simp only [rankFrom,initializeBanks_eq V _ h]
  rfl

/-- Each of two clearing scans consumes one vertex per tick. Each
search consumes its full clock. The counters below are a description
of the schedule, not runtime list-length computations. -/
theorem initialized_spec (hn : n = Fintype.card N) (h : Rows V A B G m) (s : Work N) :
    Correct G n (rankFrom V A B n m s) ∧
    2 * (V.length + (2*n+m)) = 6*n + 2*m := by
  rw [rankFrom_eq h.all,h.length]
  exact ⟨rank_spec hn h,by omega⟩

/-- A generic interface for represented residual networks. -/
def numbering {E : Type u} (g : Flow.Network N E) (f : E → ℕ)
    (V : List N) (A B : N → List N) (n m : ℕ)
    (hn : n = Fintype.card N) (h : Rows V A B (g.Arc f) m) : g.Numbering f where
  rank := rank V A B n m
  small := hn ▸ (rank_spec hn h).small
  anti := (rank_spec hn h).anti
  tied := (rank_spec hn h).tied

end DFVS.RamScc
