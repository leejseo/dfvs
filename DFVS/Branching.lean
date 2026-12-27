import DFVS.Hierarchy
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Products of branching factors, §5 and Appendix A

The sharp estimate uses integer arithmetic. Weight the s-th binomial term by
(2t)^(n-s), then bound the full binomial expansion in blocks of length t.
This charges only one bit per block, so the deletion overheads are summable.
-/
open Finset

namespace DFVS

private theorem block_growth (t m : ℕ) (hm : m ≤ t) :
    (2*t+1)^m ≤ (2*t)^m * 2 := by
  have h (k : ℕ) (hk : k ≤ t) :
      (2*t+1)^k * (2*t+1-k) ≤ (2*t)^k * (2*t+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ha : (2*t+1)*(2*t+1-(k+1)) ≤ (2*t+1-k)*(2*t) := by
        rw [show 2*t+1-(k+1) = 2*t-k by omega, show 2*t+1-k = (2*t-k)+1 by omega,
          add_mul, one_mul, add_mul, one_mul, mul_comm (2*t)]
        exact Nat.add_le_add_left (Nat.sub_le _ _) _
      rw [pow_succ, mul_assoc, pow_succ, mul_right_comm ((2*t)^k)]
      exact (Nat.mul_le_mul_left _ ha).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (ih (by omega)))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*t+1-m by omega)
  rw [mul_assoc ((2*t)^m)]
  exact (h m hm).trans (Nat.mul_le_mul_left _ (by omega))

private theorem weighted_growth (n t : ℕ) (ht : 0 < t) :
    (2*t+1)^n ≤ (2*t)^n * 2^(n/t+1) := by
  have hr := (Nat.mod_lt n ht).le
  calc
    (2*t+1)^n = ((2*t+1)^t)^(n/t) * (2*t+1)^(n%t) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≤ ((2*t)^t * 2)^(n/t) * ((2*t)^(n%t)*2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (block_growth t t le_rfl) _) (block_growth t _ hr)
    _ = (2*t)^n * 2^(n/t+1) := by
      rw [mul_pow, mul_mul_mul_comm, ← pow_mul, ← pow_add, Nat.div_add_mod, pow_succ]

private theorem twice_le_two_pow (t : ℕ) : 2*t ≤ 2^t := by
  cases t with
  | zero => simp
  | succ t =>
    rw [pow_succ, mul_comm (2^t)]
    exact Nat.mul_le_mul_left 2 Nat.lt_two_pow_self

/-- A log-free weighted binomial estimate. -/
theorem choose_weighted_aux (n s t k : ℕ) (ht : 0 < t) (hk : 2*t ≤ 2^k) :
    n.choose s ≤ 2^(k*s + (n/t+1)) := by
  by_cases hs : s ≤ n
  · have h : (2*t)^(n-s) * n.choose s ≤ (2*t+1)^n := by
      rw [add_comm, add_pow]
      simp only [one_pow, one_mul, Nat.cast_id]
      exact single_le_sum (f := fun x => (2*t)^(n-x) * n.choose x) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hs))
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < 2*t) (n := n-s))
    calc
      _ ≤ (2*t)^n * 2^(n/t+1) := h.trans (weighted_growth n t ht)
      _ = (2*t)^(n-s) * ((2*t)^s * 2^(n/t+1)) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hs]
      _ ≤ (2*t)^(n-s) * 2^(k*s+(n/t+1)) := by
        rw [pow_add 2 (k*s), pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

theorem choose_weighted_le (n s t : ℕ) (ht : 0 < t) :
    n.choose s ≤ 2^(t*s + (n/t+1)) :=
  choose_weighted_aux n s t t ht (twice_le_two_pow t)

/-- The "in particular" estimate of Theorem 11. The quotient and the logarithm are rounded
down, so the bound also implies the version with real logarithms. -/
theorem sharp_log_factor (d s : ℕ) (hs : 0 < s) :
    2^(d+s+1) * (2*(d+s)).choose s ≤ 2^(d + 7*s*Nat.log2 (2*(d+s)/s)) := by
  let n := 2*(d+s)
  let t := n/s
  have ht2 : 2 ≤ t := (Nat.le_div_iff_mul_le hs).mpr (by dsimp only [n]; omega)
  have ht : 0 < t := by omega
  have hl : 1 ≤ t.log2 := (Nat.le_log2 ht.ne').mpr ht2
  have hdiv : n/t < 2*s := by
    rw [Nat.div_lt_iff_lt_mul ht]
    have hlt : n < (t+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self t)
    refine hlt.trans_le ((Nat.mul_le_mul_right s (show t+1 ≤ 2*t by omega)).trans ?_)
    exact le_of_eq (by ring)
  have hk : 2*t ≤ 2^(t.log2+2) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ Nat.lt_log2_self.le
  refine (Nat.mul_le_mul_left _ (choose_weighted_aux n s t (t.log2+2) ht hk)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change d+s+1 + ((t.log2+2)*s + (n/t+1)) ≤ d + 7*s*t.log2
  rw [add_mul, mul_comm t.log2, mul_assoc 7]
  have h := Nat.le_mul_of_pos_right s hl
  omega

/-- Cost of a single candidate-family guess under Theorem 11. -/
theorem sharp_factor_le (d s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    2^(d+s+1) * (2*(d+s)).choose s ≤ 2^(d + 6*(t*s) + 2*d/t) := by
  have hdiv : 2*(d+s)/t ≤ 2*d/t + 2*s := by
    rw [Nat.div_le_iff_le_mul ht]
    have hm := (Nat.div_le_iff_le_mul ht).mp (le_refl (2*d/t))
    have hst : s ≤ s*t := Nat.le_mul_of_pos_right _ ht
    rw [add_mul, mul_assoc 2]
    omega
  have hst : s ≤ t*s := Nat.le_mul_of_pos_left _ ht
  refine (Nat.mul_le_mul_left _ (choose_weighted_le (2*(d+s)) s t ht)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Number of possible guesses for the nested unions of starting layers. -/
def nestedProduct (H r : ℕ) (w : ℕ → ℕ) : ℕ :=
  ∏ i ∈ range (levels H - 1), (anchor H r w i).choose (anchor H r w (i+1))

theorem nestedProduct_le (H : ℕ) (w : ℕ → ℕ) :
    nestedProduct H (offset H w) w ≤ 2^(2 * ∑ j ∈ Icc 1 H, w j) := by
  unfold nestedProduct
  refine le_trans (prod_le_prod' fun i _ => Nat.choose_le_two_pow _ _) ?_
  rw [prod_pow_eq_pow_sum]
  apply Nat.pow_le_pow_right (by decide)
  exact (sum_le_sum_of_subset (range_mono (Nat.sub_le _ _))).trans (sum_anchor_le H w)

/-- Lines 6 through 9, including the initial-interval exception. The period at i+1
bounds the number of eligible indices for each partition element. -/
def intervalFactor (cap : ℕ → ℕ → ℕ) (H r : ℕ) (w z : ℕ → ℕ) (i a : ℕ) : ℕ :=
  (if a = 1 then 1 else cap (levelD H r z i a) (levelS H r w i a)) *
    period (i+1) ^ levelS H r w i a

/-- Product of separator, family and partition branching factors inside Algorithm 1. -/
def branchProduct (cap : ℕ → ℕ → ℕ) (H r : ℕ) (w z : ℕ → ℕ) : ℕ :=
  (∏ j ∈ Icc 1 H, 4 ^ z j) *
  ∏ i ∈ range (levels H), ∏ a ∈ starts H r (i+1), intervalFactor cap H r w z i a

/-- An interval at level i+1 contains at most one selected index in each
successive block of length period i. -/
theorem selected_count_le {H r i a : ℕ} (ha : a ∈ starts H r (i+1)) :
    ((Icc a (stop H r (i+1) a)).filter (fun j => j % period i = r % period i)).card
      ≤ period (i+1) / period i := by
  rw [← card_range (period (i+1) / period i)]
  apply card_le_card_of_injOn (fun j => (j-a) / period i)
  · intro j hj
    obtain ⟨haj,hjc⟩ := mem_Icc.mp (mem_filter.mp hj).1
    have hlen := stop_length ha
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (period_pos i), Nat.div_mul_cancel (period_dvd (Nat.le_succ i))]
    change j-a < period (i+1)
    omega
  · intro j hj k hk he
    obtain ⟨hj,hjm⟩ := mem_filter.mp hj
    obtain ⟨hk,hkm⟩ := mem_filter.mp hk
    have haj := (mem_Icc.mp hj).1
    have hak := (mem_Icc.mp hk).1
    have hmod : (j-a) % period i = (k-a) % period i :=
      Nat.ModEq.sub_right haj hak (hjm.trans hkm.symm)
    have h := Nat.div_add_mod (j-a) (period i)
    change (j-a) / period i = (k-a) / period i at he
    rw [hmod,he,Nat.div_add_mod] at h
    omega

/-- The partition estimate also applies when no layer is selected and s=0. -/
theorem partition_le {H r i a : ℕ} (ha : a ∈ starts H r (i+1)) (s : ℕ) :
    ((Icc a (stop H r (i+1) a)).filter (fun j => j % period i = r % period i)).card ^ s
      ≤ period (i+1) ^ s := by
  exact Nat.pow_le_pow_left ((selected_count_le ha).trans (Nat.div_le_self _ _)) _

private theorem sum_div_le (S : Finset ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ S, f j / n ≤ (∑ j ∈ S, f j) / n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Nat.add_le_add_left ih _).trans (Nat.div_add_div_le_add_div)

section Cost

variable {cap : ℕ → ℕ → ℕ} {c H h b : ℕ} {w z : ℕ → ℕ}

private theorem intervalFactor_le
    (hc : ∀ d s t, 0 < s → 0 < t → cap d s ≤ 2^(c*d + 6*(t*s) + 2*d/t))
    (hw : ∀ j ∈ Icc 1 H, 0 < w j)
    {r i a : ℕ} (ha : a ∈ starts H r (i+1)) :
    intervalFactor cap H r w z i a ≤
      2^(c * levelD H r z i a + 8 * (tower i * levelS H r w i a) + 2 * levelD H r z i a / tower i) := by
  let d := levelD H r z i a
  let s := levelS H r w i a
  let t := tower i
  have hf : (if a = 1 then 1 else cap d s) ≤ 2^(c*d + 6*(t*s) + 2*d/t) := by
    split
    · exact Nat.pow_pos (by decide)
    · exact hc d s t (levelS_pos ha (by assumption) hw) (tower_pos i)
  unfold intervalFactor
  rw [period_succ, ← pow_mul]
  refine (Nat.mul_le_mul_right _ hf).trans ?_
  rw [← pow_add]
  dsimp only [d,s,t]
  apply Nat.pow_le_pow_right (by decide)
  exact le_of_eq (by ring)

private theorem level_product_le
    (hc : ∀ d s t, 0 < s → 0 < t → cap d s ≤ 2^(c*d + 6*(t*s) + 2*d/t))
    (hw : ∀ j ∈ Icc 1 H, 0 < w j) (hz : ∑ j ∈ Icc 1 H, z j ≤ b) (r i : ℕ) :
    (∏ a ∈ starts H r (i+1), intervalFactor cap H r w z i a) ≤
      2^(c*b + 8 * (tower i * anchor H r w i) + 2*b/tower i) := by
  refine (prod_le_prod' fun _ ha => intervalFactor_le (z := z) hc hw ha).trans ?_
  rw [prod_pow_eq_pow_sum]
  apply Nat.pow_le_pow_right (by decide)
  simp only [sum_add_distrib, ← mul_sum, sum_levelD, sum_levelS]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left c hz) _) ?_
  refine le_trans (sum_div_le _ (fun a => 2 * levelD H r z i a) _) ?_
  rw [← mul_sum, sum_levelD]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left 2 hz)

theorem branchProduct_le
    (hc : ∀ d s t, 0 < s → 0 < t → cap d s ≤ 2^(c*d + 6*(t*s) + 2*d/t))
    (hw : ∀ j ∈ Icc 1 H, 0 < w j) (hH : H ≤ h) (hh : ∑ j ∈ Icc 1 H, w j ≤ h)
    (hz : ∑ j ∈ Icc 1 H, z j ≤ b) :
    branchProduct cap H (offset H w) w z ≤ 2^(c*b*logStar h + 16*h + 6*b) := by
  have hsep : (∏ j ∈ Icc 1 H, 4 ^ z j) ≤ 2^(2*b) := by
    rw [prod_pow_eq_pow_sum, pow_mul]
    exact Nat.pow_le_pow_right (by decide) hz
  refine (Nat.mul_le_mul hsep
    (prod_le_prod' fun i _ => level_product_le hc hw hz (offset H w) i)).trans ?_
  rw [prod_pow_eq_pow_sum, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
  have h1 : levels H * (c*b) ≤ c*b*logStar h := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ ((levels_le_logStar H).trans (logStar_mono hH))
  have h2 := (anchorCost_le H w).trans (Nat.mul_le_mul_left 2 hh)
  have h3 := sum_div_tower (2*b) (levels H)
  unfold anchorCost at h2
  omega

/-- Includes the outer choice of layer widths, separator sizes, and nested unions. -/
theorem total_branching_le
    (hc : ∀ d s t, 0 < s → 0 < t → cap d s ≤ 2^(c*d + 6*(t*s) + 2*d/t))
    (hw : ∀ j ∈ Icc 1 H, 0 < w j) (hH : H ≤ h) (hh : ∑ j ∈ Icc 1 H, w j ≤ h)
    (hz : ∑ j ∈ Icc 1 H, z j ≤ b) :
    2^(2*h+b) * nestedProduct H (offset H w) w * branchProduct cap H (offset H w) w z
      ≤ 2^(c*b*logStar h + 24*(h+b)) := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (nestedProduct_le H w))
    (branchProduct_le hc hw hH hh hz)).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Proposition 9, branching estimate using Lemma 8. -/
theorem coarse_branching_le
    (hc : ∀ d s, 0 < s → cap d s ≤ 8^(d+s))
    (hw : ∀ j ∈ Icc 1 H, 0 < w j) (hH : H ≤ h) (hh : ∑ j ∈ Icc 1 H, w j ≤ h)
    (hz : ∑ j ∈ Icc 1 H, z j ≤ b) :
    2^(2*h+b) * nestedProduct H (offset H w) w * branchProduct cap H (offset H w) w z
      ≤ 2^(3*b*logStar h + 24*(h+b)) := by
  refine total_branching_le ?_ hw hH hh hz
  intro d s t hs ht
  refine (hc d s hs).trans ?_
  rw [show 8 = (2:ℕ)^3 by rfl, ← pow_mul]
  have := Nat.le_mul_of_pos_left s ht
  have hm := Nat.zero_le (2*d/t)
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Theorem 2, branching estimate using Theorem 11. -/
theorem sharp_branching_le
    (hc : ∀ d s, 0 < s → cap d s ≤ 2^(d+s+1) * (2*(d+s)).choose s)
    (hw : ∀ j ∈ Icc 1 H, 0 < w j) (hH : H ≤ h) (hh : ∑ j ∈ Icc 1 H, w j ≤ h)
    (hz : ∑ j ∈ Icc 1 H, z j ≤ b) :
    2^(2*h+b) * nestedProduct H (offset H w) w * branchProduct cap H (offset H w) w z
      ≤ 2^(b*logStar h + 24*(h+b)) := by
  have hc' : ∀ d s t, 0 < s → 0 < t → cap d s ≤ 2^(1*d + 6*(t*s) + 2*d/t) := by
    intro d s t hs ht
    rw [one_mul]
    exact (hc d s hs).trans (sharp_factor_le d s t hs ht)
  simpa only [one_mul] using total_branching_le hc' hw hH hh hz

end Cost

end DFVS
