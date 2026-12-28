import DFVS.RamMedian
import DFVS.RamGraphSearch
import DFVS.RamNet
import DFVS.RamDivision

/-! # One root query with median selection from the very same flow -/
namespace DFVS.Indexed
open Recursive Finset Cut Cut.Net Median

/-- These conditions are stated with the instances used in the
recursive decomposition. The indexed implementations can use any
decidable equality on the vertex addresses. -/
def AtRoot (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) :
    Option (Mask q.V × Mask q.V) → Prop := by
  classical
  exact fun z => match z with
    | none => ∀ A, Allowed q v B A → k < (boundary q.G A).card
    | some p => ∃ M, Allowed q v B M ∧ (boundary q.G M).card ≤ k ∧
        (∀ A, Allowed q v B A → (boundary q.G M).card ≤ (boundary q.G A).card) ∧
        Junction q.G (univ \ B) v (boundary q.G M).card (mass q) (read p.1) (read p.2)

namespace Data
variable {V : Type} [Fintype V] [i : DecidableEq V] {d : Data V}

def rootPair (d : Data V) (v : V) (B : Mask V) (k : ℕ) :
    Code (Option (Mask V × Mask V)) := do
  let W ← d.materialize (diff one B)
  let P ← d.materialize (single v)
  let Z ← d.materialize zero
  let result ← d.flowTables W P Z P k Z Z
  match result with
  | none => return none
  | some t =>
    let r ← d.labels (d.net W P Z P k Z Z) t.1
    let pair ← RamMedian.program d r t.2.1 t.2.2
    return some pair

theorem rootPair_time (d : Data V) (v : V) (B : Mask V) (k : ℕ) :
    (d.rootPair v B k).time ≤ 700*(k+1)*d.vol := by
  simp only [rootPair,Code.time_bind,time_materialize]
  let W := (d.materialize (diff one B)).val
  let P := (d.materialize (single v)).val
  let Z := (d.materialize zero).val
  have h := d.flowTables_bound W P Z P k Z Z
  dsimp only [W,P,Z] at h
  rw [Nat.mul_assoc] at h ⊢
  have hv : 0 < d.vol := Nat.succ_pos _
  have hw : d.vs.length < d.vol := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  have ha : d.vol ≤ (k+1)*d.vol := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  split
  · rw [Code.time_pure]
    omega
  next t _ =>
    have hr := d.time_labels (d.net W P Z P k Z Z) t.1
    have hp := RamMedian.time_program d (d.labels (d.net W P Z P k Z Z) t.1).val t.2.1 t.2.2
    dsimp only [W,P,Z] at hr hp
    simp only [Code.time_bind,Code.time_pure]
    omega

private theorem failed (v : V) (B : Mask V) (k : ℕ)
    (h : ∀ X, (RamMedian.net d v B k).Side X → (RamMedian.net d v B k).cut X ≤ k → False) :
    ∀ A : Finset V, Allowed d.graph v (read B) A → k < (Cut.boundary d.rel A).card := by
  intro A ha
  have hr : Req d.rel (univ \ read B) {v} {v} ∅ ∅ A :=
    ⟨(RamMedian.allowed_eq _ _ _ _).mp ha,empty_subset _,by simp⟩
  apply lt_of_not_ge
  intro he
  apply h (encode d.rel A) encode_side
  rw [RamMedian.net,encode_cut hr,price_eq]
  simpa using he

private theorem fail_post (v : V) (B : Mask V) (k : ℕ)
    (h : ∀ A : Finset V, Allowed d.graph v (read B) A → k < (Cut.boundary d.rel A).card) :
    AtRoot d.graph v (read B) k none := by
  have e : i = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  subst i
  exact h

private theorem pair_post (v : V) (B : Mask V) (k μ : ℕ) (p : Mask V × Mask V)
    (hk : μ ≤ k) (hex : ∃ X, Optimal d.rel (univ \ read B) v μ X)
    (hl : ∀ A : Finset V, Allowed d.graph v (read B) A → μ ≤ (Cut.boundary d.rel A).card)
    (hj : Junction d.rel (univ \ read B) v μ (mass d.graph) (read p.1) (read p.2)) :
    AtRoot d.graph v (read B) k (some p) := by
  obtain ⟨M,hM,he⟩ := hex
  have ha := (RamMedian.allowed_eq d v B M).mpr hM
  subst μ
  have e : i = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  subst i
  exact ⟨M,ha,hk,hl,hj⟩

theorem Valid.rootPair (hd : d.Valid) (v : V) (B : Mask V) (k : ℕ) :
    AtRoot d.graph v (read B) k (d.rootPair v B k).val := by
  simp only [Data.rootPair,Code.val_bind,hd.materialize]
  let W := diff one B
  let P := single v
  let g := d.net W P zero P k zero zero
  have hg : g = RamMedian.net d v B k := by
    simp only [g,W,P,net_eq,read_diff,read_one,read_single,read_zero,RamMedian.net]
  have hp := hd.flowTables_spec W P zero P k zero zero
  cases hz : (d.flowTables W P zero P k zero zero).val with
  | none =>
    have h := hp.fail hz
    change ∀ X, g.Side X → g.cut X ≤ k → False at h
    rw [hg] at h
    exact fail_post v B k (failed v B k h)
  | some t =>
    obtain ⟨⟨μ,hk,hf,hn⟩,hs,ht⟩ := hp.ok t hz
    obtain ⟨o,ho⟩ := hd.labels g t.1
    simp only [Code.val_bind,Code.val_pure]
    rw [ho]
    obtain ⟨hex,hl,hj⟩ := RamMedian.program_of_eq hd v B k hg hf hn hk o _ _ hs ht
    exact pair_post v B k μ _ hk hex hl hj

end Data
end DFVS.Indexed
