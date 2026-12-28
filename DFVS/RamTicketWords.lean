import DFVS.RamTicketProgram

/-!
# Width bounds for the ticket program

The countdown over pairs of unary masks and the individual radices
each fit in 4(h+b+1) bits. The same width covers the products before
the exact divisions in the binomial loop, even when computing the
second entry of the minimum defining cap. This is a bound on local
arithmetic, independent of the number of tickets. Time observations
and the specification list are not operands of the program.
-/
namespace DFVS.RamTicket
open Finset Indexed
variable {h b : ℕ}

def wordBits (h b : ℕ) := 4*(h+b+1)

def Fits (h b x : ℕ) : Prop := x < 2^wordBits h b

theorem Fits.down {x y : ℕ} (hy : Fits h b y) (hx : x ≤ y) : Fits h b x := hx.trans_lt hy

private theorem small {x : ℕ} (hx : x ≤ 2^(4*(h+b)+1)) : Fits h b x :=
  hx.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold wordBits; omega))

private theorem power_fits {x : ℕ} (hx : x ≤ 4*(h+b)+1) : Fits h b (2^x) :=
  small (Nat.pow_le_pow_right (by decide) hx)

theorem counter_fits (h b : ℕ) :
    Fits h b (power (2*h+b)) ∧ Fits h b (power (h+b)) ∧ Fits h b (h+b+1) := by
  simp only [power_eq]
  exact ⟨power_fits (by omega),power_fits (by omega),
    (power_fits (x := h+b) (by omega)).down Nat.lt_two_pow_self⟩

/-- A zero bit increments only the leading digit, if one exists. -/
theorem unpack_digits (k x : ℕ) : digits (unpack k x).1 ≤ k := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [unpack]
    have h := ih (x/2)
    split
    · cases e : (unpack k (x/2)).1 with
      | nil => exact Nat.zero_le _
      | cons y ys =>
        rw [e,digits] at h
        rw [bump,digits]
        omega
    · rw [digits]; omega

private theorem read_sum (d : ℕ) (hd : d ≤ 1) (xs : List ℕ) :
    (∑ i ∈ Icc 1 xs.length, read d xs i) ≤ digits xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [digits]
  | append_singleton xs x ih =>
    have hdigit (L : List ℕ) : digits (L ++ [x]) = digits L + (x+1) := by
      induction L with
      | nil => simp [digits]
      | cons y ys hy => simp only [List.cons_append,digits,hy,add_assoc]
    rw [List.length_append,List.length_singleton,upto_succ,hdigit]
    apply Nat.add_le_add
    · refine le_trans (sum_le_sum ?_) ih
      intro i hi
      have h := mem_Icc.mp hi
      have e : 1 ≤ i ∧ i ≤ (xs ++ [x]).length := by simp; omega
      rw [read,read,dif_pos e,dif_pos h,List.getElem_append_left (by omega)]
    · have e : 1 ≤ xs.length+1 ∧ xs.length+1 ≤ (xs ++ [x]).length := by simp
      rw [read,dif_pos e,List.getElem_append_right (by omega)]
      simpa using hd

/-- Even a discarded pair of unary vectors has small validation sums. -/
theorem validation_fits (a : Outer h b) :
    Fits h b (∑ j ∈ Icc 1 (unpack h a.1).1.length, read 1 (unpack h a.1).1 j) ∧
    Fits h b (∑ j ∈ Icc 1 (unpack (h+b) a.2).1.length, read 0 (unpack (h+b) a.2).1 j) := by
  have hf := (counter_fits h b).2.2
  exact ⟨hf.down (((read_sum _ le_rfl _).trans (unpack_digits _ _)).trans (by omega)),
    hf.down (((read_sum _ (Nat.zero_le _) _).trans (unpack_digits _ _)).trans (by omega))⟩

variable (p : Profile h b)

theorem tower_fits {i : ℕ} (hi : i ≤ levels p.H) :
    Fits h b (tower i) ∧ Fits h b (period i) := by
  have ht : Fits h b (period i) := (power_fits (by omega)).down (period_bound p hi)
  exact ⟨ht.down (tower_le_period i),ht⟩

/-- The score uses only levels below the root. A summand and each
partial sum are bounded by the whole nonnegative sum. -/
theorem score_bound (r : ℕ) : anchorCost p.H p.w r ≤ h*(h*h) := by
  have ht (i : ℕ) (hi : i ∈ range (levels p.H)) :
      tower i * anchor p.H r p.w i ≤ h*h := by
    have e : period i < p.H :=
      lt_of_not_ge fun H => (mem_range.mp hi).not_ge (levels_le H)
    exact Nat.mul_le_mul
      ((tower_le_period i).trans (e.le.trans p.ht))
      ((anchor_antitone _ _ _ (Nat.zero_le i)).trans_eq ((anchor_zero _ _ _).trans p.sw))
  refine (sum_le_card_nsmul _ _ _ ht).trans ?_
  rw [card_range,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_le_mul_right _ (level_bound p)

theorem score_fits (r : ℕ) : Fits h b (anchorCost p.H p.w r) := by
  have e : h ≤ 2^h := Nat.lt_two_pow_self.le
  refine small ((score_bound p r).trans
    ((Nat.mul_le_mul e (Nat.mul_le_mul e e)).trans ?_))
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem choose_fits {n : ℕ} (hn : n ≤ 2*(h+b)) (k : ℕ) :
    Fits h b (chooseAt n k).val ∧ Fits h b ((chooseAt n k).val * (n-k)) := by
  have he : Fits h b (2^(2*n)) := power_fits (by omega)
  rw [chooseAt_val]
  refine ⟨(power_fits (x := n) (by omega)).down (Nat.choose_le_two_pow n k),he.down ?_⟩
  simpa only [binom_eq] using binom_numerator n k

theorem mask_fits (i : ℕ) : Fits h b ((p.count i).choose (p.count (i+1))) := by
  have hi := mask_size p i
  exact (power_fits (by omega)).down (Nat.choose_le_two_pow _ _)

theorem cut_fits (j : ↥(Icc 1 p.H)) : Fits h b (4^(p.z j)) := by
  have hj := width_bound p j
  rw [show 4 = 2^2 by decide,← pow_mul]
  exact power_fits (by omega)

/-- Both candidates for the option radix fit before taking their minimum. -/
theorem option_fits (i : ℕ) (a : ↥(starts p.H p.r (i+1))) :
    let d := p.budgetAt i a
    let s := p.sizeAt i a
    Fits h b (8^(d+s)) ∧ Fits h b (2^(d+s+1) * (2*(d+s)).choose s) ∧
      Fits h b (p.optionsAt i a) := by
  have hd := budget_bound p i a
  have hs := size_bound p i a
  dsimp only
  refine ⟨?_,?_,(power_fits (by omega)).down (options_bound p i a)⟩
  · rw [show 8 = 2^3 by decide,← pow_mul]
    exact power_fits (by omega)
  · apply Fits.down _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))
    rw [← pow_add]
    exact power_fits (by omega)

theorem wordBits_le {k : ℕ} (hw : h ≤ k+1) (hb : b ≤ k) :
    wordBits h b ≤ 8*(k+1) := by
  unfold wordBits
  omega

end DFVS.RamTicket
