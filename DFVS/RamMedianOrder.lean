import DFVS.RamMedianProgram

/-! # A chain of projected optima for any blocked feasible flow -/
namespace DFVS.RamMedian
open Indexed Recursive Cut Cut.Net Flow.Network Median Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {d : Data V} {v : V} {B : Mask V} {μ k : ℕ}

noncomputable abbrev net (d : Data V) (v : V) (B : Mask V) (k : ℕ) :=
  network d.rel (univ \ read B) {v} ∅ {v} ∅ ∅ k

private noncomputable def classicalEq (V : Type) : DecidableEq V :=
  fun _ _ => Classical.propDecidable _

theorem net_eq (d : Data V) (v : V) (B : Mask V) (k : ℕ) :
    rootNet d.graph v (read B) k = net d v B k := by
  exact congrArg (fun e => @net V _ e d v B k)
    (Subsingleton.elim (classicalEq V) (inferInstance : DecidableEq V))

theorem allowed_eq (d : Data V) (v : V) (B : Mask V) (X : Finset V) :
    Allowed d.graph v (read B) X ↔ Legal d.rel (univ \ read B) {v} {v} X := by
  let key := fun (e : DecidableEq V) => @sdiff (Finset V) (@Finset.instSDiff V e)
    (univ : Finset V) (read B)
  have he := congrArg key (Subsingleton.elim (classicalEq V) (inferInstance : DecidableEq V))
  exact iff_of_eq (congrArg (fun W => Legal d.rel W {v} {v} X) he)

private theorem encoded_side (k : ℕ) {X : Finset V}
    (h : Legal d.rel (univ \ read B) {v} {v} X) :
    (net d v B k).cut (encode d.rel X) = (boundary d.rel X).card := by
  have hq : Req d.rel (univ \ read B) {v} {v} ∅ ∅ X := ⟨h,empty_subset _,by simp⟩
  rw [net,encode_cut hq,price_eq]
  simp

structure Chain (G : V → V → Prop) (W : Finset V) (v : V) (μ : ℕ)
    (layer : ℕ → Finset V) : Prop where
  opt : ∀ i, Optimal G W v μ (layer i)
  ordered : ∀ i, layer i ⊆ layer (i+1)
  extreme : ∀ X, Optimal G W v μ X →
    layer 0 ⊆ X ∧ X ⊆ layer (Fintype.card (Node V))
  adj : ∀ i X, Optimal G W v μ X →
    layer i ⊆ X → X ⊆ layer (i+1) → X = layer i ∨ X = layer (i+1)

variable {f : Edge d.rel → ℕ}

theorem lower (hf : (net d v B k).Feasible f μ) (X : Finset V)
    (h : Allowed d.graph v (read B) X) : μ ≤ (boundary d.rel X).card := by
  rw [← encoded_side k ((allowed_eq _ _ _ _).mp h)]
  exact hf.lower encode_side

theorem chain (hf : (net d v B k).Feasible f μ)
    (hn : ¬ (net d v B k).Can f (net d v B k).src (net d v B k).dst)
    (hk : μ ≤ k) (o : (net d v B k).Numbering f) :
    Chain d.rel (univ \ read B) v μ (fun i => decode (o.side i)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hs := o.side_src hn i
    have he := o.minimum hf hn i
    have hc := he.le.trans hk
    have ha := (decode_req hs hc).1
    have hd := decode_le hs hc
    rw [price_eq] at hd
    refine ⟨ha,le_antisymm ?_ (lower hf _ ((allowed_eq _ _ _ _).mpr ha))⟩
    exact (Nat.le_add_right _ _).trans (hd.trans he.le)
  · exact fun i _ h => mem_decode.mpr (o.side_mono (Nat.le_succ i) (mem_decode.mp h))
  · intro X hx
    have hc := (encoded_side k hx.1).trans hx.2
    obtain ⟨hl,hr⟩ := o.extremes hf encode_side hc
    exact ⟨fun _ h => mem_orig.mp (hl (mem_decode.mp h)),
      fun _ h => mem_decode.mpr (hr (mem_orig.mpr h))⟩
  · intro i X hx hL hR
    by_cases h : X ⊆ decode (o.side i)
    · exact .inl (Subset.antisymm h hL)
    obtain ⟨u,hu,hu'⟩ := not_subset.mp h
    right
    apply Subset.antisymm hR
    intro w hw
    by_contra hw'
    have huj := o.side_jump (mem_decode.mp (hR hu)) (fun h => hu' (mem_decode.mpr h))
    have hwj := o.side_jump (mem_decode.mp hw) (fun h => hw' (hL (mem_decode.mpr h)))
    have hc := (encoded_side k hx.1).trans hx.2
    exact hw' (mem_orig.mp (minimum_closed hf encode_side hc (mem_orig.mpr hu)
      (o.tied (huj.trans hwj.symm))))

end DFVS.RamMedian
