import DFVS.Branching

/-!
# Running-time arithmetic, §§5.2–6 and the end of Appendix A

Parameter a is 3 for the coarse proof and 1 for the sharp proof. The parameter c
accounts for the exponential cost of one primitive operation and can absorb
fixed implementation constants. Writing k+1 in the linear term also covers k=0.

The numerical lemmas separate the elementary summations from the external
recursive compression theorem (Theorem 3).
-/
open Finset

namespace DFVS

/-- Number of intervals visited along a full branch, plus the final check. -/
def steps (H r : ℕ) : ℕ :=
  H + 1 + ∑ i ∈ range (levels H), (starts H r (i+1)).card

theorem steps_le {H h : ℕ} (hH : H ≤ h) (r : ℕ) : steps H r ≤ (h+1)^2 := by
  have hv : ∑ i ∈ range (levels H), (starts H r (i+1)).card ≤ levels H * H := by
    calc
      _ ≤ ∑ _ ∈ range (levels H), H := by
        apply sum_le_sum
        intro i _
        exact (card_filter_le _ _).trans (by simp [Nat.card_Icc])
      _ = levels H * H := by simp
  have hh := (levels_le_logStar H).trans (logStar_le_self H)
  have hq := hv.trans (Nat.mul_le_mul (hh.trans hH) hH)
  unfold steps
  rw [sq, add_mul, mul_add, mul_one, one_mul]
  omega

theorem steps_exp_le {H h : ℕ} (hH : H ≤ h) (r : ℕ) : steps H r ≤ 2^(2*h) := by
  rw [mul_comm, pow_mul]
  exact (steps_le hH r).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self 2)

/-- Uniform disjoint-compression time bound. -/
def disjointTime (a c h b n m : ℕ) : ℕ :=
  2^(a*b*logStar h + c*(h+b+1)) * (n+m)

/-- Count one unit of work per interval and one per separator. All work within
one such unit (including multiple guesses and checks) is charged to stepTime. -/
theorem branch_time_le {a c H r h b n m num stepTime : ℕ}
    (hH : H ≤ h) (hnum : num ≤ 2^(a*b*logStar h + 24*(h+b)))
    (hstep : stepTime ≤ 2^(c*(h+b+1)) * (n+m)) :
    num * steps H r * stepTime ≤ disjointTime a (c+26) h b n m := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul hnum (steps_exp_le hH r)) hstep).trans ?_
  unfold disjointTime
  rw [← mul_assoc, ← pow_add, ← pow_add, add_mul  c]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- The dominating function for an arbitrary-size compression set. -/
def psi (a c k : ℕ) : ℕ :=
  2^(a*k*logStar k + (a+2*c+1)*(k+1))

theorem psi_ge (a c k : ℕ) : k ≤ psi a c k := by
  have hk : k ≤ (a+2*c+1)*(k+1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (hk.trans (Nat.le_add_left ..)))

theorem psi_doubles (a c k : ℕ) : 2 * psi a c k ≤ psi a c (k+1) := by
  unfold psi
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have hk := Nat.mul_le_mul (Nat.mul_le_mul_left a (Nat.le_succ k)) (logStar_mono (Nat.le_succ k))
  change a*k*logStar k ≤ a*(k+1)*logStar (k+1) at hk
  rw [Nat.mul_succ (a+2*c+1) (k+1)]
  omega

/-- Enumerate every intersection of a target set with at most k+1 terminals. -/
theorem compression_time_le {h b k : ℕ} (a c n m : ℕ) (hh : h ≤ k+1) (hb : b ≤ k) :
    2^(k+1) * disjointTime a c h b n m ≤ psi a c k * (n+m) := by
  unfold disjointTime psi
  rw [← mul_assoc, ← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have hf := Nat.mul_le_mul (Nat.mul_le_mul_left a hb)
    ((logStar_mono hh).trans (logStar_succ k))
  have hc := Nat.mul_le_mul_left c (show h+b+1 ≤ 2*(k+1) by omega)
  rw [Nat.mul_succ] at hf
  rw [mul_left_comm, ← mul_assoc] at hc
  rw [add_mul, add_mul, one_mul, Nat.mul_succ a k]
  omega

/-- Budgets 0 through k are tried in increasing order. -/
theorem psi_sum (a c k : ℕ) :
    ∑ j ∈ range (k+1), psi a c j ≤ 2 * psi a c k := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [sum_range_succ]
    have := psi_doubles a c k
    omega

theorem arbitrary_compression_time_le (a c k w n m : ℕ) :
    ∑ j ∈ range (k+1), w * (psi a c j * (n+m)) ≤ 2 * psi a c k * w * (n+m) := by
  rw [← mul_sum, ← sum_mul, ← mul_assoc, mul_comm w]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (psi_sum a c k))

/-- Uniform output bound after applying the LRS multiplier. -/
def fullTime (a c k n m : ℕ) : ℕ :=
  2^(a*k*logStar k + c*(k+1)) * (n+m)

/-- Absorb the multiplier k+1 of recursive compression and the geometric sum. -/
theorem lrs_time_le (a c k n m : ℕ) :
    (k+1) * (2 * psi a c k * (n+m)) ≤ fullTime a (a+2*c+2) k n m := by
  unfold psi fullTime
  rw [← mul_assoc, ← mul_assoc]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right 2 (show k+1 ≤ 2^k from Nat.lt_two_pow_self)))).trans ?_
  rw [← pow_succ, ← pow_add, show a+2*c+2 = (a+2*c+1)+1 by omega, add_mul (a+2*c+1), one_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem arc_size_le (k n m : ℕ) :
    (k+1)*n+m + 2*(k+1)*m ≤ 3*(k+1)*(n+m) := by
  rw [mul_add (3*_)]
  have hm : m ≤ (k+1)*m := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  simp only [mul_assoc]
  omega

/-- Corollary 10. The subdivision and copying factor fits in the linear term
of the exponent. -/
theorem arc_time_le (a c k n m : ℕ) :
    fullTime a c k ((k+1)*n+m) (2*(k+1)*m) ≤ fullTime a (c+2) k n m := by
  have hk : 3*(k+1) ≤ 2^(2*(k+1)) := by
    have hx : 3*(k+1) ≤ 2^2*2^k := Nat.mul_le_mul (by decide) Nat.lt_two_pow_self
    rw [← pow_add] at hx
    exact hx.trans (Nat.pow_le_pow_right (by decide) (by omega))
  unfold fullTime
  refine (Nat.mul_le_mul_left _ ((arc_size_le k n m).trans (Nat.mul_le_mul_right _ hk))).trans ?_
  rw [← mul_assoc, ← pow_add, add_mul c, ← add_assoc]

/-- For k ≥ 2 the entire exponent is at most a constant times k log* k. -/
theorem coarse_time_asymptotic {k : ℕ} (a c n m : ℕ) (hk : 2 ≤ k) :
    fullTime a c k n m ≤ 2^((a+2*c)*k*logStar k) * (n+m) := by
  have hp : 0 < logStar k := by
    by_contra! h
    have he := le_tower_logStar k
    rw [Nat.eq_zero_of_le_zero h, tower_zero] at he
    omega
  unfold fullTime
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  rw [add_mul, add_mul]
  refine Nat.add_le_add_left ?_ _
  rw [mul_comm 2, mul_assoc c]
  exact (Nat.mul_le_mul_left _ (show k+1 ≤ 2*k by omega)).trans (Nat.le_mul_of_pos_right _ hp)

end DFVS
