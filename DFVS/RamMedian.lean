import DFVS.RamMedianOrder

/-!
# Linear-time median selection for an arbitrary blocked integral flow

The residual graph need not be the one obtained by any particular
choice of augmenting paths. The input to the postprocessing program
consists of the original graph and three indexed tables only.
-/

namespace DFVS.RamMedian
open Indexed Recursive Cut Cut.Net Flow.Network Median Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {d : Data V} {v : V} {B : Mask V} {μ k : ℕ}

theorem entry_spec {E : Type} {g : Flow.Network (Node V) E} {f : E → ℕ}
    (o : g.Numbering f) (s t : Mask (Node V))
    (hs : ∀ x, s x = true ↔ g.Can f g.src x)
    (ht : ∀ x, t x = true ↔ g.Can f x g.dst)
    (i : ℕ) (hi : i ≤ Fintype.card (Node V)) :
    read (side (entry (Fintype.card (Node V)) o.rank s t) i) = decode (o.side i) := by
  ext x
  rw [mem_read,side,decide_eq_true_eq,entry,mem_decode,Numbering.mem_side,← hs,← ht]
  rw [node_count] at hi
  cases s (orig x) <;> cases t (orig x) <;> simp
  omega

omit [DecidableEq V] in
theorem entry_le {E : Type} {g : Flow.Network (Node V) E} {f : E → ℕ}
    (o : g.Numbering f) (s t : Mask (Node V)) (v : V) :
    entry (Fintype.card (Node V)) o.rank s t v ≤ Fintype.card (Node V)+1 := by
  have := o.small (orig v)
  unfold entry
  split_ifs <;> omega

theorem pair_spec {A : ℕ → Finset V} {W : Finset V}
    (hd : d.Valid) (h : Chain d.rel W v μ A) (a : V → ℕ)
    (hm : ∀ i, i ≤ Fintype.card (Node V) → read (side a i) = A i) :
    let n := Fintype.card (Node V)
    let b := histogram (n+1) (events d a)
    let z := pair n a (scan b (mass d.graph univ) (n+1)).1
    Junction d.rel W v μ (mass d.graph) (read z.1) (read z.2) := by
  let n := Fintype.card (Node V)
  let b := histogram (n+1) (events d a)
  let total := mass d.graph univ
  have hc (i : ℕ) (hi : i ≤ n) : cumulative b (i+1) = mass d.graph (A i) := by
    rw [cumulative_spec _ (Nat.lt_succ_of_le hi)]
    apply events_count hd
    intro x
    rw [← hm i hi,mem_read,side,decide_eq_true_eq]
  obtain ⟨_,hn,hs⟩ := scan_spec b total (n+1)
  change Junction _ _ _ _ _ (read (pair n a (scan b total (n+1)).1).1)
    (read (pair n a (scan b total (n+1)).1).2)
  cases he : (scan b total (n+1)).1 with
  | none =>
    have hl := hn he
    rw [hc n le_rfl] at hl
    simp only [pair,hm n le_rfl,read_one]
    exact ⟨subset_univ _,.inr ⟨h.opt _,hl⟩,.inl rfl,
      fun X hx hL _ => .inl (Subset.antisymm (h.extreme X hx).2 hL)⟩
  | some j =>
    obtain ⟨hj,hl,hh⟩ := hs j he
    have hj' : j ≤ n := Nat.le_of_lt_succ hj
    rw [hc j hj'] at hh
    cases j with
    | zero =>
      simp only [pair,read_zero,hm 0 hj']
      exact ⟨empty_subset _,.inl rfl,.inr ⟨h.opt _,hh⟩,
        fun X hx _ hR => .inr (Subset.antisymm hR (h.extreme X hx).1)⟩
    | succ i =>
      have hi := (Nat.le_succ i).trans hj'
      rw [hc i hi] at hl
      simp only [pair,hm i hi,hm (i+1) hj']
      exact ⟨h.ordered i,.inr ⟨h.opt _,hl⟩,.inr ⟨h.opt _,hh⟩,h.adj i⟩

/-- A version allowing the caller to supply a network definition with
the same mathematical value as rootNet. -/
theorem program_of_eq (hd : d.Valid) (v : V) (B : Mask V) (k : ℕ)
    {g : Flow.Network (Node V) (Edge d.rel)} (hg : g = net d v B k)
    {f : Edge d.rel → ℕ} {μ : ℕ} (hf : g.Feasible f μ)
    (hn : ¬ g.Can f g.src g.dst) (hk : μ ≤ k)
    (o : g.Numbering f) (s t : Mask (Node V))
    (hs : ∀ x, s x = true ↔ g.Can f g.src x)
    (ht : ∀ x, t x = true ↔ g.Can f x g.dst) :
    (∃ X, Optimal d.rel (univ \ read B) v μ X) ∧
    (∀ X, Allowed d.graph v (read B) X → μ ≤ (boundary d.rel X).card) ∧
    Junction d.rel (univ \ read B) v μ (mass d.graph)
      (read (program d o.rank s t).val.1) (read (program d o.rank s t).val.2) := by
  subst g
  have hc := chain hf hn hk o
  have low := lower hf
  refine ⟨⟨_,hc.opt 0⟩,low,?_⟩
  rw [program_value hd]
  exact pair_spec hd hc _ (entry_spec o s t hs ht)

noncomputable abbrev root (d : Data V) (v : V) (B : Mask V) (k : ℕ) :
    Flow.Network (Node V) (Edge d.rel) :=
  rootNet d.graph v (read B) k

theorem program_spec (hd : d.Valid) (v : V) (B : Mask V) (k : ℕ)
    {f : Edge d.rel → ℕ} {μ : ℕ} (hf : (root d v B k).Feasible f μ)
    (hn : ¬ (root d v B k).Can f (root d v B k).src (root d v B k).dst) (hk : μ ≤ k)
    (o : (root d v B k).Numbering f) (s t : Mask (Node V))
    (hs : ∀ x, s x = true ↔ (root d v B k).Can f (root d v B k).src x)
    (ht : ∀ x, t x = true ↔ (root d v B k).Can f x (root d v B k).dst) :
    (∃ X, Optimal d.rel (univ \ read B) v μ X) ∧
    (∀ X, Allowed d.graph v (read B) X → μ ≤ (boundary d.rel X).card) ∧
    Junction d.rel (univ \ read B) v μ (mass d.graph)
      (read (program d o.rank s t).val.1) (read (program d o.rank s t).val.2) :=
  program_of_eq hd v B k (net_eq d v B k) hf hn hk o s t hs ht

end DFVS.RamMedian
