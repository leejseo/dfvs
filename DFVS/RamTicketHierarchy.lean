import DFVS.RamTicketScalar
import DFVS.Traversal

/-!
# Indexed hierarchy arithmetic

The common shift and number of levels are computed once. A query for
an interval end scans the possible starts in increasing order. A width
or deletion-budget query sums the corresponding part of the two input
vectors. In the ticket program both vectors are indexed arrays.
-/
namespace DFVS.RamTicket
open Indexed Finset
variable {h b : ℕ}

def prepare (p : Profile h b) : Code (Meta p) := do
  let x ← attach (layout p)
  return metadata p x

theorem prepare_time (p : Profile h b) : (prepare p).time ≤ 2^(10*(h+b+1)) := by
  simp only [prepare,Code.time_bind,Code.time_pure,time_attach]
  have h₀ := layout_time p
  have h₁ : (layout p).time + 1 + 1 ≤ 32*(h+1)^3 := by
    ring_nf at h₀ ⊢
    omega
  have h₂ : h+1 ≤ 2^h := Nat.lt_two_pow_self
  refine h₁.trans ((Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left h₂ 3)).trans ?_)
  rw [show 32 = 2^5 by decide,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

namespace Meta
variable {p : Profile h b} (d : Meta p)

def begins (i t a : ℕ) : Bool :=
  decide (1 ≤ a ∧ a ≤ p.H ∧ (a = 1 ∨ i < d.L ∧ a%t = d.r%t))

@[simp] theorem begins_iff (i a : ℕ) :
    d.begins i (period i) a = true ↔ a ∈ starts p.H p.r i := by
  simp only [begins,decide_eq_true_eq,d.levels_eq,d.offset_eq,mem_starts]

def start (i a : ℕ) : Code Bool := do
  let t ← periodAt i
  return d.begins i t a

@[simp] theorem start_val (i a : ℕ) :
    (d.start i a).val = decide (a ∈ starts p.H p.r i) := by
  simp only [start,Code.val_bind,Code.val_pure,periodAt_val]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem start_time (i a : ℕ) (hi : i ≤ h) : (d.start i a).time ≤ 16*(h+1) := by
  simp only [start,Code.time_bind,Code.time_pure,periodAt_time]
  omega

private def least (H a : ℕ) (B : ℕ → Bool) : ℕ → Code ℕ
  | 0 => .ret (H+1)
  | k+1 => do
    let j ← least H a B k
    return if a < k+1 ∧ B (k+1) then min j (k+1) else j

private theorem least_time (H a : ℕ) (B : ℕ → Bool) (k : ℕ) :
    (least H a B k).time = 2*k+1 := by
  induction k <;> simp_all [least]
  omega

private theorem least_val (H a : ℕ) (B : ℕ → Bool) (k : ℕ) :
    let m := (least H a B k).val
    m ≤ H+1 ∧ (m = H+1 ∨ m ≤ k ∧ a < m ∧ B m = true) ∧
      ∀ j, j ≤ k → a < j → B j = true → m ≤ j := by
  induction k with
  | zero =>
    rw [least,Code.val_ret]
    exact ⟨le_rfl,Or.inl rfl,by intros; omega⟩
  | succ k ih =>
    obtain ⟨hle,hs,hmin⟩ := ih
    simp only [least,Code.val_bind,Code.val_pure]
    split
    next hb =>
      refine ⟨(min_le_left _ _).trans hle,?_,?_⟩
      · rcases min_choice (least H a B k).val (k+1) with he|he
        · rw [he]
          exact hs.imp_right fun h => ⟨h.1.trans (Nat.le_succ _),h.2⟩
        · rw [he]
          exact .inr ⟨le_rfl,hb⟩
      · intro j hj hm ht
        rcases Nat.eq_or_lt_of_le hj with rfl|h
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hmin j (by omega) hm ht)
    next hb =>
      refine ⟨hle,hs.imp_right (fun h => ⟨h.1.trans (Nat.le_succ _),h.2⟩),?_⟩
      intro j hj hm ht
      rcases Nat.eq_or_lt_of_le hj with rfl|h
      · exact (hb ⟨hm,ht⟩).elim
      · exact hmin j (by omega) hm ht

def last (i a : ℕ) : Code ℕ := do
  let t ← periodAt i
  let m ← least p.H a (d.begins i t) p.H
  return m-1

@[simp] theorem last_val (i a : ℕ) : (d.last i a).val = stop p.H p.r i a := by
  simp only [last,Code.val_bind,Code.val_pure,periodAt_val]
  let S := insert (p.H+1) ((starts p.H p.r i).filter fun j => a < j)
  have hs : S.Nonempty := ⟨p.H+1,mem_insert_self ..⟩
  let m := (least p.H a (d.begins i (period i)) p.H).val
  change m-1 = S.min' hs - 1
  congr 1
  obtain ⟨hle,hm,hmin⟩ := least_val p.H a (d.begins i (period i)) p.H
  apply le_antisymm
  · have ht := min'_mem S hs
    rcases mem_insert.mp ht with he|he
    · exact hle.trans_eq he.symm
    · obtain ⟨hj,ha⟩ := mem_filter.mp he
      exact hmin _ (mem_starts.mp hj).2.1 ha ((d.begins_iff _ _).mpr hj)
  · apply min'_le
    exact mem_insert.mpr (hm.imp_right fun h =>
      mem_filter.mpr ⟨(d.begins_iff _ _).mp h.2.2,h.2.1⟩)

private theorem last_exact (i a : ℕ) : (d.last i a).time = i+2*p.H+7 := by
  simp only [last,Code.time_bind,Code.time_pure,periodAt_time,least_time]
  omega

theorem last_time (i a : ℕ) (hi : i ≤ h) : (d.last i a).time ≤ 16*(h+1) := by
  rw [last_exact]
  have := p.ht
  omega

def pos (i c : ℕ) : Code ℕ := do
  let t ← periodAt i
  return if 1 ≤ c ∧ c ≤ p.H then
    if i < d.L ∧ d.r % t ≤ c then
      let u := d.r % t
      max 1 (u + t * ((c-u) / t))
    else 1
  else 0

@[simp] theorem pos_val (i c : ℕ) : (d.pos i c).val = locate p.H p.r i c := by
  simp only [pos,Code.val_bind,Code.val_pure,periodAt_val,d.levels_eq,d.offset_eq,locate]

theorem pos_time (i c : ℕ) (hi : i ≤ h) : (d.pos i c).time ≤ 16*(h+1) := by
  simp only [pos,Code.time_bind,Code.time_pure,periodAt_time]
  omega

def cnt (i : ℕ) := anchorAt p.H d.r p.w i

@[simp] theorem cnt_val (i : ℕ) : (d.cnt i).val = p.count i := by
  simp only [cnt,anchorAt_val,d.offset_eq,Profile.count]

theorem cnt_time (i : ℕ) (hi : i ≤ h) : (d.cnt i).time ≤ 16*(h+1) := by
  refine (anchorAt_time _ _ _ _).trans ?_
  have := p.ht
  omega

def del (_ : Meta p) (j : ℕ) : Code ℕ := .ret (p.z j)

@[simp] theorem del_val (j : ℕ) : (d.del j).val = p.z j := rfl

theorem del_time (j : ℕ) : (d.del j).time ≤ 16*(h+1) := by
  change 1 ≤ 16*(h+1)
  omega


private def interval (i a : ℕ) (f : ℕ → ℕ) : Code ℕ := do
  let c ← d.last (i+1) a
  let j := max 1 a
  span (fun k => .ret (f k)) j (c+1-j)

private theorem interval_val (i a : ℕ) (f : ℕ → ℕ) (hz : f 0 = 0) :
    (d.interval i a f).val = ∑ j ∈ Icc a (stop p.H p.r (i+1) a), f j := by
  rw [interval,Code.val_bind,last_val]
  let c := stop p.H p.r (i+1) a
  have e : (∑ j ∈ Icc (max 1 a) c, f j) = ∑ j ∈ Icc a c, f j := by
    apply sum_subset (Icc_subset_Icc (le_max_right 1 a) le_rfl)
    intro j hj hn
    simp only [mem_Icc] at hj hn
    rwa [show j = 0 by omega]
  rw [← e]
  rcases le_or_gt (max 1 a) c with h|h
  · exact span_Icc (fun k => .ret (f k)) _ _ h
  · change (span (fun k => .ret (f k)) _ (c+1-max 1 a)).val = _
    rw [show c+1-max 1 a = 0 by omega,span,Code.val_ret,Icc_eq_empty_of_lt h,sum_empty]

private theorem interval_time (i a : ℕ) (f : ℕ → ℕ) :
    (d.interval i a f).time ≤ i+6*p.H+10 := by
  simp only [interval,Code.time_bind,last_val,last_exact]
  have hs : stop p.H p.r (i+1) a ≤ p.H := by
    have h := (least_val p.H a (d.begins (i+1) (period (i+1))) p.H).1
    rw [← d.last_val]
    simp only [last,Code.val_bind,Code.val_pure,periodAt_val]
    omega
  have h := span_time (fun k => .ret (f k)) (max 1 a)
    (stop p.H p.r (i+1) a+1-max 1 a) 1 (fun _ _ => le_rfl)
  omega

def width (i a : ℕ) : Code ℕ := do
  let t ← periodAt i
  d.interval i a (fun j => if j%t = d.r%t then p.w j else 0)

@[simp] theorem width_val (i a : ℕ) : (d.width i a).val = p.sizeAt i a := by
  simp only [width,Code.val_bind,periodAt_val,d.offset_eq,Profile.sizeAt,levelS]
  apply interval_val
  simp [(p.pad 0 (by simp)).1]

theorem width_time (i a : ℕ) (hi : i ≤ h) : (d.width i a).time ≤ 16*(h+1) := by
  rw [width,Code.time_bind,periodAt_time]
  have := p.ht
  exact (Nat.add_le_add_right (Nat.add_le_add_left (interval_time d i a _) _) _).trans (by omega)

def budget (i a : ℕ) : Code ℕ := d.interval i a p.z

@[simp] theorem budget_val (i a : ℕ) : (d.budget i a).val = p.budgetAt i a :=
  interval_val d _ _ _ (p.pad 0 (by simp)).2

theorem budget_time (i a : ℕ) (hi : i ≤ h) : (d.budget i a).time ≤ 16*(h+1) := by
  have := p.ht
  exact (interval_time _ _ _ _).trans (by omega)

end Meta
end DFVS.RamTicket
