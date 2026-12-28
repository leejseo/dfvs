import DFVS.RamDivideRoot
import DFVS.RamDivideRegion

/-!
# Iterated positive-return cuts in the indexed graph

Only the two materialized masks S and B persist from one round to
the next. The flow, labels and reachability tables used by a round
are local to that round. Tests of the outer regions use the indexed
cycle program on the original graph with the complement masked off.
-/
namespace DFVS.Indexed
open Recursive Finset Median

section
open scoped Classical
variable {q : Graph.{0}} {v : q.V} {k t : ℕ} {S B : Finset q.V}

/-- A successful root query either gives a valid plan now or certifies
the invariant for the strictly shorter remaining search. -/
private theorem continue_round (hk : 1 ≤ k) (hv : Pos q.G ∅ v v)
    (st : Stage q v k (t+1) S B) (p : Mask q.V × Mask q.V)
    (hr : AtRoot q v B k (some p)) :
    let R := read p.1
    let Y := read p.2
    match regionPlan q k S B R Y with
    | some z => Good q k z
    | none => Stage q v k t (extend q S R Y) (gap q B R Y) := by
  obtain ⟨M,hM,hb,hmin,hj⟩ := hr
  have sz := st.size
  rw [Nat.succ_mul] at sz
  obtain ⟨hs,hg⟩ := hj.bounds (root_cut_pos hv hM) hmin
  have hl : 2*(q.induce (read p.1)).size ≤ q.size := by
    rcases hj.light with he|he
    · simp [he]
    simpa only [mass,induce_univ] using he.2
  have hh : q.size ≤ 2*(q.induce (read p.2)).size := by
    rcases hj.heavy with he|he
    · rw [he,induce_univ]; omega
    simpa only [mass,induce_univ] using he.2.le
  have hcard : (extend q S (read p.1) (read p.2)).card ≤ 4*(k+1)^2 :=
    (card_union_le _ _).trans (by omega)
  have hc := regionPlan_spec st.blocks hj.sub hl hh hcard hk
  dsimp only
  cases he : regionPlan q k S B (read p.1) (read p.2) with
  | none =>
    rw [he] at hc
    exact next_stage st hM hb hmin hs hg hc
  | some z => rw [he] at hc; exact hc

end

namespace Data
variable {V : Type} [Fintype V] [i : DecidableEq V] {d : Data V} {k : ℕ}

def smaller (k : ℕ) (S B : Mask V) : Division V := ⟨S,B,zero,k-1⟩

def rounds (d : Data V) (v : V) (k : ℕ) : ℕ → Mask V → Mask V → Code (Division V)
  | 0, S, B => return smaller k S B
  | t+1, S, B => do
    let z ← d.rootPair v B k
    match z with
    | none => return smaller k S B
    | some p =>
      let result ← d.regions k S B p.1 p.2
      match result.1 with
      | some plan => return plan
      | none => .step fun _ => rounds d v k t result.2.1 result.2.2

omit [DecidableEq V] in
theorem smaller_plan (d : Data V) (S B : Mask V) :
    (smaller k S B).plan d = shrink d.graph k (read S) (read B) := by
  unfold smaller Division.plan shrink
  congr 1
  exact @read_zero V _

theorem Valid.rounds (hd : d.Valid) {v : V} (hk : 1 ≤ k) (hv : Pos d.rel ∅ v v)
    (t : ℕ) (S B : Mask V) (st : Stage d.graph v k t (read S) (read B)) :
    Good d.graph k ((d.rounds v k t S B).val.plan d) := by
  induction t generalizing S B with
  | zero =>
    rw [Data.rounds,Code.val_pure,smaller_plan]
    exact shrink_good hk (by simpa using st.size) st.blocks st.root
      (by simpa using st.progress)
  | succ t ih =>
    have hr := hd.rootPair v B k
    rw [Data.rounds,Code.val_bind]
    cases he : (d.rootPair v B k).val with
    | none =>
      rw [he] at hr
      have := st.size
      change Good d.graph k ((smaller k S B).plan d)
      rw [smaller_plan]
      exact shrink_good hk (by omega) st.blocks st.root hr
    | some p =>
      rw [he] at hr
      have hc := continue_round hk hv st p hr
      obtain ⟨hplan,hS,hB⟩ := hd.regions k S B p.1 p.2
      dsimp only at hc ⊢
      rw [← hplan] at hc
      rw [Code.val_bind]
      cases hx : (d.regions k S B p.1 p.2).val.1 with
      | none =>
        rw [hx] at hc
        apply ih
        let z := (d.regions k S B p.1 p.2).val
        change Stage d.graph v k t (@read V _ z.2.1) (@read V _ z.2.2)
        dsimp only [z]
        rw [hS,hB]
        exact hc
      | some r => rw [hx] at hc; exact hc

theorem rounds_time (d : Data V) (v : V) (k t : ℕ) (S B : Mask V) :
    (d.rounds v k t S B).time ≤ t*(1400*((k+1)*d.vol))+1 := by
  induction t generalizing S B with
  | zero => simp [rounds]
  | succ t ih =>
    have hv : 0 < d.vol := Nat.succ_pos _
    have hw : d.vol ≤ (k+1)*d.vol := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h := d.rootPair_time v B k
    rw [Nat.mul_assoc] at h
    rw [rounds,Code.time_bind,Nat.succ_mul]
    cases hz : (d.rootPair v B k).val with
    | none =>
      simp only [Code.time_pure]
      omega
    | some p =>
      have hr := d.time_regions k S B p.1 p.2
      simp only [Code.time_bind]
      cases hx : (d.regions k S B p.1 p.2).val.1 with
      | some _ => rw [Code.time_pure]; omega
      | none =>
        rw [Code.time_step]
        have := ih (d.regions k S B p.1 p.2).val.2.1 (d.regions k S B p.1 p.2).val.2.2
        omega

/-- The zero mask is initialized once. An acyclic input has two empty
children. A cycle and budget zero give an immediate negative answer. -/
def split (d : Data V) (k : ℕ) : Code (Option (Division V)) := do
  let z ← d.materialize zero
  let x ← d.pivot z
  match x with
  | none => return some ⟨z,z,z,k⟩
  | some v =>
    if k = 0 then return none
    else
      let S ← d.materialize (single v)
      let B ← d.materialize (diff one S)
      let r ← d.rounds v k (k+1) S B
      return some r

omit [DecidableEq V] in
private theorem empty_good (k : ℕ) (h : FVS d.rel ∅) :
    Good d.graph k ((⟨zero,zero,zero,k⟩ : Division V).plan d) := by
  have he : ((⟨zero,zero,zero,k⟩ : Division V).plan d) = ⟨∅,∅,∅,k⟩ := by
    unfold Division.plan
    congr 1 <;> exact @read_zero V _
  rw [he]
  refine ⟨by simp,⟨by simp,by simp,by simp,fun u _ hu hw => ?_⟩,.inl ⟨rfl,?_⟩⟩
  · exact (h u (hu.trans hw)).elim
  · change 2*((d.graph.induce ∅).size+(d.graph.induce ∅).size) ≤ d.graph.size
    simp

theorem Valid.split_spec (hd : d.Valid) (k : ℕ) :
    ((d.split k).val = none → ¬ d.graph.Yes k) ∧
    (∀ r, (d.split k).val = some r → Good d.graph k (r.plan d)) := by
  simp only [Data.split,Code.val_bind,hd.materialize]
  have hp := hd.pivot zero
  rw [read_zero] at hp
  cases he : (d.pivot zero).val with
  | none =>
    simp only [Code.val_pure,reduceCtorEq,IsEmpty.forall_iff,
      Option.some.injEq,forall_eq',true_and]
    exact empty_good k (hp.1.mp he)
  | some v =>
    have hv := hp.2 v he
    by_cases hk : k = 0
    · subst k
      simp only [if_pos,Code.val_pure,reduceCtorEq,IsEmpty.forall_iff,implies_true,
        and_true,forall_true_left]
      rintro ⟨X,hc,hf⟩
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)] at hf
      exact hf v hv
    · simp only [if_neg hk,Code.val_bind,hd.materialize,Code.val_pure,reduceCtorEq,
        IsEmpty.forall_iff,Option.some.injEq,forall_eq',true_and]
      apply hd.rounds (Nat.pos_of_ne_zero hk) hv
      have e : i = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
      subst i
      classical
      change Stage d.graph v k (k+1) (@read V _ (single v)) (@read V _ (diff one (single v)))
      rw [read_diff,read_one,read_single]
      exact start_stage _ _ _

theorem Valid.split_time (hd : d.Valid) (k : ℕ) :
    (d.split k).time ≤ 2^16*(k+1)^3*d.vol := by
  have hw : d.vs.length < d.vol := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  have h₁ : d.vol ≤ (k+1)^2*d.vol := Nat.le_mul_of_pos_left _ (by positivity)
  have h₂ : (k+1)^2*d.vol ≤ (k+1)^3*d.vol :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hp := d.time_pivot zero
  rw [Nat.mul_assoc (2^16)]
  simp only [Data.split,Code.time_bind,hd.materialize,time_materialize]
  cases he : (d.pivot zero).val with
  | none =>
    simp only [Code.time_pure]
    omega
  | some v =>
    have h := d.rounds_time v k (k+1) (single v) (diff one (single v))
    rw [show (k+1)*(1400*((k+1)*d.vol)) = 1400*((k+1)^2*d.vol) by ring] at h
    by_cases hk : k = 0
    · simp only [if_pos hk,Code.time_pure]
      omega
    · simp only [if_neg hk,Code.time_bind,hd.materialize,time_materialize,Code.time_pure]
      omega

end Data
end DFVS.Indexed
