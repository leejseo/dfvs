import DFVS.RamWalk

/-! # Cost of a ticket, including failed choices -/
namespace DFVS.Indexed.Data
open RamTicket Finset
variable {V : Type} [DecidableEq V] [Fintype V] {d : Data V} (hd : d.Valid)
variable {h b : ℕ} {p : Profile h b} (t : Meta p) (W : Mask V)

omit [DecidableEq V] [Fintype V] in
theorem parameter (d : Data V) (h b : ℕ) : h+1 ≤ 2^(5*(h+b))*d.vol :=
  (Nat.lt_two_pow_self (n := h)).trans_le
    ((Nat.le_mul_of_pos_right _ d.vol_pos).trans (d.small (by omega)))

omit [Fintype V] in
theorem nested_time (d : Data V) (q : p.Masks) (i : ℕ) :
    (d.nested t W q i).time ≤ (i+1)*(2^(h+6)*d.vol) := by
  have hv := d.unit_cost h
  have hx : h+1 ≤ 2^h*d.vol := (Nat.lt_two_pow_self (n := h)).trans_le
    (Nat.le_mul_of_pos_right _ d.vol_pos)
  induction i with
  | zero => simp only [nested,Code.time_pure,zero_add,one_mul]; exact d.vol_pos.trans_le (d.unit_cost _)
  | succ i ih =>
    rw [nested]
    split
    next hi =>
      have hl := level_bound p
      rw [t.levels_eq] at hi
      have hc := t.cnt_time (i+1) (by omega)
      simp only [Code.time_bind]
      have hf := d.thin_time (d.nested t W q i).val h (t.cnt (i+1)).val
        (q ⟨i,mem_range.mpr hi⟩).val
      rw [add_mul (i+1),one_mul]
      rw [pow_add,mul_right_comm] at hf
      rw [pow_add,mul_right_comm] at ih ⊢
      omega
    · rw [Code.time_pure]
      exact d.vol_pos.trans_le ((d.unit_cost _).trans (Nat.le_mul_of_pos_left _ (by omega)))

include hd
theorem bottom_time (q : p.Cuts) (j : ℕ) (L : Mask V) (x : State V) :
    (d.bottom t W q j L x).time ≤ 2^(5*(h+b)+15)*d.vol := by
  rw [bottom]
  split
  next hj =>
    have hk : p.z j ≤ b := width_bound p ⟨j,mem_Icc.mpr hj⟩
    have hc := t.del_time j
    have hy := (hd.chooseCut_time W x.1 L x.2 (p.z j) (q ⟨j,mem_Icc.mpr hj⟩).val).trans
      (d.small (show 2*p.z j+13 ≤ 5*(h+b)+13 by omega))
    have hp := d.parameter h b
    have hv := d.unit_cost (5*(h+b))
    simp only [Code.time_bind,Code.time_pure,time_materialize,t.del_val]
    rw [pow_add (2:ℕ) (5*(h+b)) 13,mul_right_comm] at hy
    rw [pow_add,mul_right_comm]
    unfold vol at *
    omega
  · exact d.vol_pos.trans_le (d.unit_cost _)


theorem divideAt_time (i a : ℕ) (hi : i ≤ h) (A L : Mask V) (x : State V)
    (q : p.Split i a) : (d.divideAt t W i a A L x q).time ≤ 2^(5*(h+b)+17)*d.vol := by
  have hb := t.budget_time i a hi
  have hw := t.width_time i a hi
  have hp := d.parameter h b
  have hv := d.unit_cost (5*(h+b))
  have hf := hd.trace_time W x.1 L (d.materialize (capM x.2 A)).val h b
    (t.budget i a).val (attach (t.width i a)).val.val q.1.val
  rw [pow_add,mul_right_comm] at hf ⊢
  simp only [divideAt,Code.time_bind,time_attach,time_materialize]
  split <;> try simp only [Code.time_pure]
  all_goals
    generalize he : (d.color _ a (attach (t.width i a)).val.val (m := period (i+1)) _).time = m
    have hc : m ≤ 6*d.vol := by rw [← he]; apply color_time
    unfold vol at *
    omega

omit hd [DecidableEq V] [Fintype V] in
private theorem combine (d : Data V) (i b : ℕ) (hi : i ≤ h) :
    (i+1)*(2^(h+6)*d.vol) ≤ 2^(5*(h+b)+6)*d.vol := by
  rw [← mul_assoc]
  refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (show i+1 ≤ 2^h from
    lt_of_le_of_lt hi Nat.lt_two_pow_self)).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem traverse_time (q : p.Ticket) {i a : ℕ} (hi : i ≤ levels p.H)
    (ha : a ∈ starts p.H p.r i) (L : Mask V) (x : State V) :
    (d.traverse t W q i a L x).time ≤
      (stop p.H p.r i a+1-a)*((i+1)*(2^(5*(h+b)+19)*d.vol)) := by
  induction i generalizing a L x with
  | zero =>
    rw [traverse,stop_zero ha,show a+1-a = 1 by omega,zero_add,one_mul,one_mul]
    exact (bottom_time hd t W _ _ _ _).trans (d.small (by omega))
  | succ i ih =>
    have hl : i < t.L := by rw [t.levels_eq]; exact hi
    have hy : (attach (t.start (i+1) a)).val.val = true := by simp [ha]
    have hh := hi.trans (level_bound p)
    let A := (d.nested t W q.1 i).val
    let Q := q.2.2 ⟨i,mem_range.mpr hi⟩ ⟨a,ha⟩
    let P := (d.divideAt t W i a A L x Q).val
    let c := stop p.H p.r (i+1) a
    let K := 2^(5*(h+b)+19)*d.vol
    have he := stop_bounds ha
    have ht := children_time t (fun j => d.traverse t W q i j (P j)) (by omega)
      (starts_nested (Nat.le_succ i) ha) he.2 ((i+1)*K) (by
        intro j hj hjc
        exact ⟨interval_nested (Nat.le_succ i) ha hj hjc,
          fun y => ih (by omega) hj (P j) y⟩) (c+1-a) x
    have hst := t.start_time (i+1) a hh
    have hend := t.last_time (i+1) a hh
    have hn := (nested_time t W d q.1 i).trans (combine d i b (by omega))
    have hdv := divideAt_time hd t W i a (by omega) A L x Q
    simp only [traverse,dif_pos hl,Code.time_bind,dif_pos hy,time_attach,t.last_val]
    have pack : (t.start (i+1) a).time + (d.nested t W q.1 i).time +
        (d.divideAt t W i a A L x Q).time + (t.last (i+1) a).time + 5 ≤ K - 18*(h+1) := by
      have hp := d.parameter h b
      unfold K
      rw [pow_add,mul_right_comm] at hn hdv ⊢
      omega
    have hx := Nat.le_mul_of_pos_left (K - 18*(h+1)) (show 0 < c+1-a by unfold c; omega)
    have hg : 18*(h+1) ≤ K := by
      have hp := d.parameter h b
      unfold K
      rw [pow_add,mul_right_comm]
      omega
    have hsum : (c+1-a)*((i+1)*K+18*(h+1)) + (c+1-a)*(K - 18*(h+1)) =
        (c+1-a)*((i+1+1)*K) := by
      rw [← mul_add,add_assoc,add_mul (i+1),one_mul,Nat.add_sub_of_le hg]
    change _ ≤ (c+1-a)*((i+1+1)*K)
    rw [← hsum]
    unfold P at ht
    unfold A Q at ht pack hdv
    unfold c at *
    omega


theorem run_time (q : p.Ticket) (hh : 0 < h) :
    (d.run t W q).time ≤ 2^(7*(h+b)+19)*d.vol := by
  have h1 : 1 ≤ p.H := by
    by_contra! hn
    have hsw := p.sw
    simp [show p.H = 0 by omega] at hsw
    omega
  rw [run,t.levels_eq]
  have ht := traverse_time hd t W q le_rfl (one_mem_starts h1 _ _) W (zero,W)
  rw [stop_root h1,Nat.add_sub_cancel] at ht
  refine ht.trans ?_
  have hH : p.H ≤ 2^h := p.ht.trans Nat.lt_two_pow_self.le
  have hL : levels p.H + 1 ≤ 2^h := (level_bound p).trans_lt Nat.lt_two_pow_self
  rw [← mul_assoc,← mul_assoc]
  refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hH hL)).trans ?_)
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end DFVS.Indexed.Data
