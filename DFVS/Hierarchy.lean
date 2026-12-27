import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The interval hierarchy, §2 and §5.1

Layer indices are one-based and levels are zero-based.  The root consists of a
single interval even when the offset happens to fall inside it. All sums, including
the averaging argument for the common offset, use natural numbers.
-/

open Finset

namespace DFVS

def tower : ℕ → ℕ
  | 0 => 1
  | i+1 => 2 ^ tower i

@[simp] theorem tower_zero : tower 0 = 1 := rfl
theorem tower_succ (i : ℕ) : tower (i + 1) = 2 ^ tower i := rfl

theorem tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_two_pow_self

theorem tower_ge (i : ℕ) : 2 ^ i ≤ tower i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    exact Nat.pow_le_pow_right (by decide) (Nat.lt_two_pow_self.trans_le ih)

theorem tower_pos (i : ℕ) : 0 < tower i :=
  lt_of_lt_of_le (Nat.pow_pos (by decide)) (tower_ge i)

theorem tower_dvd {i l : ℕ} (h : i ≤ l) : tower i ∣ tower l := by
  cases i with
  | zero => exact one_dvd _
  | succ i =>
    cases l with
    | zero => omega
    | succ l => exact Nat.pow_dvd_pow 2 (tower_strictMono.monotone (Nat.le_of_succ_le_succ h))

def period (i : ℕ) : ℕ := tower i ^ 2

@[simp] theorem period_zero : period 0 = 1 := rfl
theorem period_pos (i : ℕ) : 0 < period i := Nat.pow_pos (tower_pos i)
theorem tower_le_period (i : ℕ) : tower i ≤ period i := Nat.le_self_pow (by decide : 2 ≠ 0) _
theorem period_dvd {i l : ℕ} (h : i ≤ l) : period i ∣ period l := pow_dvd_pow_of_dvd (tower_dvd h) 2
theorem period_mono : Monotone period :=
  fun _ l h => Nat.le_of_dvd (period_pos l) (period_dvd h)
theorem period_succ (i : ℕ) : period (i+1) = 2 ^ (2 * tower i) := by
  rw [period, tower_succ, ← pow_mul, mul_comm]

private theorem tower_exists (h : ℕ) : ∃ i, h ≤ tower i :=
  ⟨h, (Nat.lt_two_pow_self.trans_le (tower_ge h)).le⟩

def logStar (h : ℕ) : ℕ := Nat.find (tower_exists h)
theorem le_tower_logStar (h : ℕ) : h ≤ tower (logStar h) := Nat.find_spec (tower_exists h)
theorem logStar_le {h i : ℕ} (hh : h ≤ tower i) : logStar h ≤ i := Nat.find_min' (tower_exists h) hh
theorem logStar_mono : Monotone logStar := fun _ y h => logStar_le (h.trans (le_tower_logStar y))
theorem logStar_succ (k : ℕ) : logStar (k+1) ≤ logStar k + 1 :=
  logStar_le ((Nat.succ_le_succ (le_tower_logStar k)).trans Nat.lt_two_pow_self)
theorem logStar_le_self (h : ℕ) : logStar h ≤ h :=
  logStar_le (Nat.lt_two_pow_self.trans_le (tower_ge h)).le
@[simp] theorem logStar_zero : logStar 0 = 0 := Nat.eq_zero_of_le_zero (logStar_le_self 0)
@[simp] theorem logStar_one : logStar 1 = 0 := Nat.eq_zero_of_le_zero (logStar_le (by decide))

private theorem period_exists (H : ℕ) : ∃ i, H ≤ period i :=
  ⟨logStar H, (le_tower_logStar H).trans (tower_le_period _)⟩

/-- Height of the hierarchy. The one-layer case needs no recursive calls. -/
def levels (H : ℕ) : ℕ := Nat.find (period_exists H)
theorem le_period_levels (H : ℕ) : H ≤ period (levels H) := Nat.find_spec (period_exists H)
theorem levels_le {H i : ℕ} (h : H ≤ period i) : levels H ≤ i := Nat.find_min' (period_exists H) h
theorem levels_le_logStar (H : ℕ) : levels H ≤ logStar H :=
  levels_le ((le_tower_logStar H).trans (tower_le_period _))
theorem levels_pos {H : ℕ} (h : 1 < H) : 0 < levels H := by
  by_contra! hn
  have hl := le_period_levels H
  rw [Nat.eq_zero_of_le_zero hn, period_zero] at hl
  omega

section Intervals

variable {H r a b i l j : ℕ}

/-- All starting layer indices at level i. -/
def starts (H r i : ℕ) : Finset ℕ :=
  (Icc 1 H).filter fun a => a = 1 ∨ i < levels H ∧ a % period i = r % period i

theorem mem_starts : a ∈ starts H r i ↔
    1 ≤ a ∧ a ≤ H ∧ (a = 1 ∨ i < levels H ∧ a % period i = r % period i) := by
  simp only [starts, mem_filter, mem_Icc, and_assoc]

theorem one_mem_starts (h : 1 ≤ H) (r i : ℕ) : 1 ∈ starts H r i :=
  mem_starts.mpr ⟨le_rfl, h, .inl rfl⟩

theorem starts_root (h : 1 ≤ H) (r : ℕ) : starts H r (levels H) = {1} := by
  ext a
  simp only [mem_starts, mem_singleton]
  exact ⟨fun ha => ha.2.2.resolve_right (by omega), by rintro rfl; exact ⟨le_rfl,h,.inl rfl⟩⟩

theorem starts_zero (H r : ℕ) : starts H r 0 = Icc 1 H := by
  ext a
  rw [mem_starts, mem_Icc]
  refine ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,?_⟩⟩
  by_cases ha : a = 1
  · exact .inl ha
  · exact .inr ⟨levels_pos (by omega), by simp [Nat.mod_one]⟩

theorem starts_nested (h : i ≤ l) : starts H r l ⊆ starts H r i := by
  intro a ha
  obtain ⟨ha, hH, hs⟩ := mem_starts.mp ha
  refine mem_starts.mpr ⟨ha, hH, hs.imp_right fun hl => ⟨h.trans_lt hl.1, ?_⟩⟩
  rw [← Nat.mod_mod_of_dvd a (period_dvd h), hl.2, Nat.mod_mod_of_dvd _ (period_dvd h)]

private def nextStarts (H r i a : ℕ) : Finset ℕ :=
  insert (H + 1) ((starts H r i).filter fun b => a < b)

/-- Last layer index in the interval starting at a, inclusive. -/
def stop (H r i a : ℕ) : ℕ :=
  (nextStarts H r i a).min' ⟨H+1, mem_insert_self ..⟩ - 1

private theorem next_spec (ha : a ∈ starts H r i) :
    a ≤ stop H r i a ∧
    (stop H r i a = H ∨ stop H r i a + 1 ∈ starts H r i) := by
  let m := (nextStarts H r i a).min' ⟨H+1, mem_insert_self ..⟩
  have hm : m ∈ nextStarts H r i a := Finset.min'_mem _ _
  change a ≤ m - 1 ∧ (m - 1 = H ∨ m - 1 + 1 ∈ starts H r i)
  rcases mem_insert.mp hm with he | he
  · have haH := (mem_starts.mp ha).2.1
    exact ⟨by omega, Or.inl (by omega)⟩
  · obtain ⟨hb,hb'⟩ := mem_filter.mp he
    exact ⟨by omega, Or.inr (by rwa [Nat.sub_add_cancel (by omega)])⟩

theorem stop_bounds (ha : a ∈ starts H r i) :
    a ≤ stop H r i a ∧ stop H r i a ≤ H := by
  refine ⟨(next_spec ha).1, ?_⟩
  rcases (next_spec ha).2 with he | he
  · exact he.le
  · have := (mem_starts.mp he).2.1
    omega

theorem stop_lt (_ha : a ∈ starts H r i) (hb : b ∈ starts H r i) (hab : a < b) :
    stop H r i a < b := by
  have h : b ∈ nextStarts H r i a := mem_insert_of_mem (mem_filter.mpr ⟨hb,hab⟩)
  have hl := Finset.min'_le _ b h
  unfold stop
  omega

theorem stop_root (h : 1 ≤ H) (r : ℕ) : stop H r (levels H) 1 = H := by
  obtain ⟨hle, h'⟩ := next_spec (one_mem_starts h r (levels H))
  rw [starts_root h r, mem_singleton] at h'
  omega

theorem stop_zero (ha : a ∈ starts H r 0) : stop H r 0 a = a := by
  have hb := stop_bounds ha
  by_cases h : a < H
  · have hmem : a+1 ∈ starts H r 0 := by rw [starts_zero]; exact mem_Icc.mpr ⟨by omega,h⟩
    have := stop_lt ha hmem (by omega)
    omega
  · omega

private theorem next_residue (a r t : ℕ) (ht : 0 < t) :
    ∃ b, a < b ∧ b ≤ a+t ∧ b % t = r % t := by
  have h := Nat.mod_add_div a t
  have h1 := Nat.mod_lt a ht
  have h2 := Nat.mod_lt r ht
  by_cases hlt : a % t < r % t
  · exact ⟨r % t + t * (a / t), by omega, by omega, by simp⟩
  · refine ⟨r % t + t * (a / t + 1), ?_, ?_, by simp⟩ <;> rw [Nat.mul_add, mul_one] <;> omega

theorem stop_length (ha : a ∈ starts H r i) : stop H r i a + 1 - a ≤ period i := by
  have h1 := (mem_starts.mp ha).1
  have h2 := (stop_bounds ha).2
  by_cases h : i < levels H
  · obtain ⟨b,hb,hle,hmod⟩ := next_residue a r (period i) (period_pos i)
    by_cases hm : b ≤ H
    · have hb' : b ∈ starts H r i := mem_starts.mpr ⟨by omega,hm,.inr ⟨h,hmod⟩⟩
      have := stop_lt ha hb' hb
      omega
    · omega
  · have := (le_period_levels H).trans (period_mono (le_of_not_gt h))
    omega

theorem interval_unique (r i : ℕ) (hj : j ∈ Icc 1 H) :
    ∃! a, a ∈ starts H r i ∧ j ∈ Icc a (stop H r i a) := by
  obtain ⟨hj1,hjH⟩ := mem_Icc.mp hj
  let s := (starts H r i).filter (· ≤ j)
  have hs : s.Nonempty := ⟨1,mem_filter.mpr ⟨one_mem_starts (by omega) r i,hj1⟩⟩
  let a := s.max' hs
  have has : a ∈ s := max'_mem _ _
  obtain ⟨ha,haj⟩ := mem_filter.mp has
  have hstop : j ≤ stop H r i a := by
    by_contra! h
    have hm := (next_spec ha).2.resolve_left (by omega)
    have hx : stop H r i a + 1 ∈ s := mem_filter.mpr ⟨hm,h⟩
    have hx' : stop H r i a + 1 ≤ a := le_max' _ _ hx
    have := (stop_bounds ha).1
    omega
  refine ⟨a,⟨ha,mem_Icc.mpr ⟨haj,hstop⟩⟩,?_⟩
  rintro b ⟨hb,hbj⟩
  obtain ⟨hbj,hjl⟩ := mem_Icc.mp hbj
  rcases lt_trichotomy b a with h|h|h
  · have := stop_lt hb ha h
    omega
  · exact h
  · have := stop_lt ha hb h
    omega

theorem interval_nested (h : i ≤ l) (ha : a ∈ starts H r l) (hb : b ∈ starts H r i)
    (hba : b ∈ Icc a (stop H r l a)) : stop H r i b ≤ stop H r l a := by
  rcases (next_spec ha).2 with h'|h'
  · rw [h']
    exact (stop_bounds hb).2
  · exact Nat.le_of_lt_succ (stop_lt hb (starts_nested h h') (Nat.lt_succ_of_le (mem_Icc.mp hba).2))

end Intervals


/-- The total contribution of all singleton layers selected at level i. -/
def anchor (H r : ℕ) (w : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Icc 1 H, if j % period i = r % period i then w j else 0

/-- Number of deletions contributed by an interval at level i+1. -/
def levelD (H r : ℕ) (z : ℕ → ℕ) (i a : ℕ) : ℕ :=
  ∑ j ∈ Icc a (stop H r (i+1) a), z j

/-- Size of the set to be partitioned in line 9. -/
def levelS (H r : ℕ) (w : ℕ → ℕ) (i a : ℕ) : ℕ :=
  ∑ j ∈ Icc a (stop H r (i+1) a), if j % period i = r % period i then w j else 0

theorem interval_sum (H r i : ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ starts H r i, ∑ j ∈ Icc a (stop H r i a), f j = ∑ j ∈ Icc 1 H, f j := by
  have heq : (starts H r i).biUnion (fun a => Icc a (stop H r i a)) = Icc 1 H := by
    ext j
    rw [mem_biUnion]
    constructor
    · rintro ⟨a,ha,hj⟩
      exact mem_Icc.mpr ⟨(mem_starts.mp ha).1.trans (mem_Icc.mp hj).1,
        (mem_Icc.mp hj).2.trans (stop_bounds ha).2⟩
    · exact fun hj => (interval_unique r i hj).exists
  rw [← heq]
  symm
  apply sum_biUnion
  intro a ha b hb hne
  apply disjoint_left.mpr
  intro j hja hjb
  have hj : j ∈ Icc 1 H := heq ▸ mem_biUnion.mpr ⟨a,ha,hja⟩
  exact hne ((interval_unique r i hj).unique ⟨ha,hja⟩ ⟨hb,hjb⟩)

theorem sum_levelD (H r i : ℕ) (z : ℕ → ℕ) :
    ∑ a ∈ starts H r (i+1), levelD H r z i a = ∑ j ∈ Icc 1 H, z j :=
  interval_sum H r (i+1) z

theorem sum_levelS (H r i : ℕ) (w : ℕ → ℕ) :
    ∑ a ∈ starts H r (i+1), levelS H r w i a = anchor H r w i :=
  interval_sum H r (i+1) _

theorem levelS_pos {H r i a : ℕ} {w : ℕ → ℕ} (ha : a ∈ starts H r (i+1)) (ha' : a ≠ 1)
    (hw : ∀ j ∈ Icc 1 H, 0 < w j) : 0 < levelS H r w i a := by
  obtain ⟨h1,h2,h3⟩ := mem_starts.mp (starts_nested (Nat.le_succ i) ha)
  have hh : a ∈ Icc a (stop H r (i+1) a) := mem_Icc.mpr ⟨le_rfl, (stop_bounds ha).1⟩
  unfold levelS
  refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hh)
  rw [if_pos (h3.resolve_left ha').2]
  exact hw a (mem_Icc.mpr ⟨h1,h2⟩)

theorem anchor_zero (H r : ℕ) (w : ℕ → ℕ) :
    anchor H r w 0 = ∑ j ∈ Icc 1 H, w j := by
  simp only [anchor, period_zero, Nat.mod_one, if_true]

theorem anchor_antitone (H r : ℕ) (w : ℕ → ℕ) : Antitone (anchor H r w) := by
  intro i l h
  apply sum_le_sum
  intro j _
  by_cases hm : j % period l = r % period l
  · have hm' : j % period i = r % period i := by
      rw [← Nat.mod_mod_of_dvd j (period_dvd h), hm, Nat.mod_mod_of_dvd _ (period_dvd h)]
    rw [if_pos hm, if_pos hm']
  · rw [if_neg hm]; exact Nat.zero_le _

/-- A discrete geometric-series estimate, also used with deletion budgets. -/
theorem sum_div_tower (N m : ℕ) : ∑ i ∈ range m, N / tower i ≤ 2 * N := by
  have aux (n b : ℕ) : ∑ i ∈ range n, b / 2^i ≤ 2*b := by
    induction n generalizing b with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ']
      simp only [pow_succ', ← Nat.div_div_eq_div_mul, pow_zero, Nat.div_one]
      have := ih (b/2)
      omega
  exact (sum_le_sum fun i _ => Nat.div_le_div_left (tower_ge i) (Nat.pow_pos (by decide))).trans
    (aux m N)

/-- Summing a periodic indicator over a whole number of periods. -/
private theorem sum_mod_period (n t j c : ℕ) (ht : 0 < t) :
    (∑ r ∈ range (t*n), if j % t = r % t then c else 0) = n*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.succ_mul]
    congr 1
    have h : (∑ x ∈ range t, if j % t = (t*n+x) % t then c else 0) =
        ∑ x ∈ range t, if j % t = x then c else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [add_comm (t*n), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hx)]
    rw [h, sum_ite_eq, if_pos (mem_range.mpr (Nat.mod_lt _ ht))]

theorem anchor_average {H N i : ℕ} (w : ℕ → ℕ) (hd : period i ∣ N) :
    ∑ r ∈ range N, anchor H r w i = (N / period i) * ∑ j ∈ Icc 1 H, w j := by
  unfold anchor
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hh := sum_mod_period (N / period i) (period i) j (w j) (period_pos i)
  rw [Nat.mul_div_cancel' hd] at hh
  exact hh

def offsetCount (H : ℕ) : ℕ := period (levels H - 1)

theorem offsetCount_pos (H : ℕ) : 0 < offsetCount H := period_pos _
theorem offsetCount_lt {H : ℕ} (h : 1 < H) : offsetCount H < H := by
  by_contra! hh
  have : levels H ≤ levels H - 1 := levels_le hh
  have h' := levels_pos h
  omega

def anchorCost (H : ℕ) (w : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ i ∈ range (levels H), tower i * anchor H r w i

private theorem offset_exists (H : ℕ) (w : ℕ → ℕ) :
    ∃ r, r ∈ range (offsetCount H) ∧
      ∀ r' ∈ range (offsetCount H), anchorCost H w r ≤ anchorCost H w r' :=
  exists_min_image _ _ ⟨0,mem_range.mpr (offsetCount_pos H)⟩

/-- Choose the least optimal residue. -/
def offset (H : ℕ) (w : ℕ → ℕ) : ℕ := Nat.find (offset_exists H w)

theorem offset_lt (H : ℕ) (w : ℕ → ℕ) : offset H w < offsetCount H :=
  mem_range.mp (Nat.find_spec (offset_exists H w)).1

theorem anchorCost_le (H : ℕ) (w : ℕ → ℕ) :
    anchorCost H w (offset H w) ≤ 2 * ∑ j ∈ Icc 1 H, w j := by
  let N := offsetCount H
  let h := ∑ j ∈ Icc 1 H, w j
  apply Nat.le_of_mul_le_mul_left _ (offsetCount_pos H)
  calc
    N * anchorCost H w (offset H w)
      = ∑ _ ∈ range N, anchorCost H w (offset H w) := by simp
    _ ≤ ∑ r ∈ range N, anchorCost H w r :=
      sum_le_sum (Nat.find_spec (offset_exists H w)).2
    _ = ∑ i ∈ range (levels H), tower i * ∑ r ∈ range N, anchor H r w i := by
      unfold anchorCost
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ i ∈ range (levels H), N / tower i * h := by
      apply sum_le_sum
      intro i hi
      have hi' : i ≤ levels H - 1 := by have := mem_range.mp hi; omega
      have hd : period i ∣ N := period_dvd hi'
      rw [anchor_average w hd, ← mul_assoc]
      apply Nat.mul_le_mul_right
      apply (Nat.le_div_iff_mul_le (tower_pos i)).mpr
      rw [mul_comm (tower i), mul_assoc, ← sq]
      exact Nat.div_mul_le_self N (period i)
    _ = (∑ i ∈ range (levels H), N / tower i) * h := (sum_mul ..).symm
    _ ≤ 2 * N * h := Nat.mul_le_mul_right _ (sum_div_tower N _)
    _ = N * (2*h) := by ring

theorem sum_anchor_le (H : ℕ) (w : ℕ → ℕ) :
    ∑ i ∈ range (levels H), anchor H (offset H w) w i ≤ 2 * ∑ j ∈ Icc 1 H, w j :=
  le_trans (sum_le_sum fun i _ =>
    Nat.le_mul_of_pos_left _ (tower_pos i)) (anchorCost_le H w)

end DFVS
