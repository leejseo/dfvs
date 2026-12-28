import DFVS.RamTicketLoop

/-! # Computing hierarchy parameters and binomial radices

The programs use shifts to form powers of two. The last period is
formed only after the previous period was strictly smaller than H.
The offset search visits each residue once, scanning all levels and
all layer indices to compare the weighted scores.
-/
namespace DFVS.RamTicket
open Indexed Finset

def power (k : ℕ) : ℕ := 1 <<< k

@[simp] theorem power_eq (k : ℕ) : power k = 2^k := by simp [power,Nat.shiftLeft_eq]

def towerAt (i : ℕ) := Code.clock power i 1

@[simp] theorem towerAt_val (i : ℕ) : (towerAt i).val = tower i := by
  rw [towerAt,Code.val_clock]
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,power_eq,tower_succ]

@[simp] theorem towerAt_time (i : ℕ) : (towerAt i).time = i+1 := Code.time_clock _ _ _

def periodAt (i : ℕ) : Code ℕ := do
  let t ← towerAt i
  return t*t

@[simp] theorem periodAt_val (i : ℕ) : (periodAt i).val = period i := by
  simp [periodAt,period,sq]

@[simp] theorem periodAt_time (i : ℕ) : (periodAt i).time = i+3 := by
  simp [periodAt]

def climb (H : ℕ) : ℕ → ℕ → ℕ → Code ℕ
  | 0, i, _ => .ret i
  | f+1, i, t => if H ≤ t*t then .ret i else .step fun _ => climb H f (i+1) (power t)

private theorem climb_spec (H f i : ℕ) (hi : i ≤ levels H) (hf : levels H ≤ i+f) :
    (climb H f i (tower i)).val = levels H ∧
    (climb H f i (tower i)).time ≤ f+1 := by
  induction f generalizing i with
  | zero => exact ⟨by rw [climb,Code.val_ret]; omega,le_rfl⟩
  | succ f ih =>
    rw [climb]
    split
    next he =>
      have h := levels_le (H := H) (i := i) (by simpa [period,sq] using he)
      exact ⟨le_antisymm hi h,Nat.succ_le_succ (Nat.zero_le _)⟩
    next he =>
      have hl : i < levels H := lt_of_not_ge fun e => he
        (by simpa [period,sq] using (le_period_levels H).trans (period_mono e))
      rw [power_eq,← tower_succ]
      have h := ih (i+1) hl (by omega)
      exact ⟨h.1,Nat.succ_le_succ h.2⟩

def height (H : ℕ) := climb H H 0 1

theorem height_spec (H : ℕ) : (height H).val = levels H ∧ (height H).time ≤ H+1 :=
  climb_spec H H 0 (Nat.zero_le _) (by
    rw [zero_add]
    exact (levels_le_logStar H).trans (logStar_le_self H))

/-- The denominator is nonzero, and the intermediate product fits
in 2n+1 bits by binom_numerator. -/
def chooseAt (n : ℕ) : ℕ → Code ℕ
  | 0 => .ret 1
  | i+1 => do
    let x ← chooseAt n i
    return x*(n-i)/(i+1)

@[simp] theorem chooseAt_val (n k : ℕ) : (chooseAt n k).val = n.choose k := by
  induction k with
  | zero => simp [chooseAt]
  | succ k ih =>
    simp only [chooseAt,Code.val_bind,Code.val_pure,ih,← Nat.choose_succ_right_eq,
      Nat.mul_div_cancel _ (Nat.succ_pos _)]

@[simp] theorem chooseAt_time (n k : ℕ) : (chooseAt n k).time = 2*k+1 := by
  induction k <;> simp_all [chooseAt]
  omega

def span (f : ℕ → Code ℕ) (a : ℕ) : ℕ → Code ℕ
  | 0 => .ret 0
  | k+1 => do
    let s ← span f a k
    let v ← f (a+k)
    return s+v

theorem span_range (f : ℕ → Code ℕ) (k : ℕ) :
    (span f 0 k).val = ∑ j ∈ range k, (f j).val := by
  induction k with
  | zero => simp [span]
  | succ k ih => simp [span,ih,sum_range_succ]

theorem span_Icc (f : ℕ → Code ℕ) (a c : ℕ) (ha : a ≤ c) :
    (span f a (c+1-a)).val = ∑ j ∈ Icc a c, (f j).val := by
  induction c, ha using Nat.le_induction with
  | base => rw [show a+1-a = 1 by omega]; simp [span]
  | succ c hc ih =>
    rw [show c+1+1-a = (c+1-a)+1 by omega,span,sum_Icc_succ_top (by omega)]
    simp only [Code.val_bind,Code.val_pure,ih,show a+(c+1-a)=c+1 by omega]

theorem span_time (f : ℕ → Code ℕ) (a k t : ℕ)
    (ht : ∀ i, i < k → (f (a+i)).time ≤ t) :
    (span f a k).time ≤ k*(t+3)+1 := by
  induction k with
  | zero => simp [span]
  | succ k ih =>
    rw [span,Code.time_bind,Code.time_bind,Code.time_pure,Nat.succ_mul]
    have hu := ih fun i hi => ht i (by omega)
    have hs := ht k (Nat.lt_succ_self _)
    omega

def anchorAt (H r : ℕ) (w : ℕ → ℕ) (i : ℕ) : Code ℕ := do
  let d ← periodAt i
  span (fun j => .ret (if j%d = r%d then w j else 0)) 1 H

@[simp] theorem anchorAt_val (H r : ℕ) (w : ℕ → ℕ) (i : ℕ) :
    (anchorAt H r w i).val = anchor H r w i := by
  cases H with
  | zero => simp [anchorAt,anchor,span]
  | succ H =>
    rw [anchorAt,Code.val_bind,periodAt_val]
    simpa [anchor] using span_Icc (fun j => .ret (if j%period i = r%period i then w j else 0))
      1 (H+1) (Nat.succ_pos _)

theorem anchorAt_time (H r : ℕ) (w : ℕ → ℕ) (i : ℕ) :
    (anchorAt H r w i).time ≤ i+4*H+5 := by
  rw [anchorAt,Code.time_bind,periodAt_time,periodAt_val]
  have h := span_time (fun j => .ret (if j%period i = r%period i then w j else 0))
    1 H 1 (fun _ _ => le_rfl)
  omega

def score (H L : ℕ) (w : ℕ → ℕ) (r : ℕ) : Code ℕ :=
  span (fun i => do
    let t ← towerAt i
    let x ← anchorAt H r w i
    return t*x) 0 L

@[simp] theorem score_val (H : ℕ) (w : ℕ → ℕ) (r : ℕ) :
    (score H (levels H) w r).val = anchorCost H w r := by
  simp [score,span_range,anchorCost]

theorem score_time (H : ℕ) (w : ℕ → ℕ) (r : ℕ) :
    (score H (levels H) w r).time ≤ H*(6*H+12)+1 := by
  have hl := (levels_le_logStar H).trans (logStar_le_self H)
  refine (span_time _ _ _ (6*H+9) ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _)
  intro i hi
  simp only [Code.time_bind,Code.time_pure,towerAt_time,towerAt_val,zero_add]
  have h := anchorAt_time H r w i
  omega

/-- A strict update preserves the first minimizer when scores tie. -/
def best (f : ℕ → Code ℕ) : ℕ → Code (ℕ × ℕ)
  | 0 => do
    let x ← f 0
    return (0,x)
  | k+1 => do
    let y ← best f k
    let x ← f (k+1)
    return if x < y.2 then (k+1,x) else y

private theorem best_spec (f : ℕ → Code ℕ) (k : ℕ) :
    let r := (best f k).val
    r.1 ≤ k ∧ r.2 = (f r.1).val ∧
      ∀ j, j ≤ k → r.2 ≤ (f j).val ∧ ((f j).val ≤ r.2 → r.1 ≤ j) := by
  induction k with
  | zero =>
    simp only [best,Code.val_bind,Code.val_pure]
    exact ⟨le_rfl,trivial,by rintro j hj; obtain rfl := Nat.eq_zero_of_le_zero hj; simp⟩
  | succ k ih =>
    obtain ⟨hl,he,hm⟩ := ih
    simp only [best,Code.val_bind,Code.val_pure]
    split
    next hx =>
      refine ⟨le_rfl,rfl,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · simp
      · have := (hm j (by omega)).1
        omega
    next hx =>
      refine ⟨by omega,he,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · omega
      · exact hm j (by omega)

theorem best_time (f : ℕ → Code ℕ) (k t : ℕ) (h : ∀ j, (f j).time ≤ t) :
    (best f k).time ≤ (k+1)*(t+3) := by
  induction k with
  | zero =>
    rw [best,Code.time_bind,Code.time_pure,zero_add,one_mul]
    have := h 0
    omega
  | succ k ih =>
    rw [best,Code.time_bind,Code.time_bind,Code.time_pure,Nat.succ_mul (k+1)]
    have := h (k+1)
    omega

private theorem first_min (H : ℕ) (w : ℕ → ℕ) (r : ℕ) (hr : r < offsetCount H)
    (h : ∀ j, j < offsetCount H → anchorCost H w r ≤ anchorCost H w j ∧
      (anchorCost H w j ≤ anchorCost H w r → r ≤ j)) : r = offset H w := by
  apply le_antisymm
  · have ho := offset_lt H w
    apply (h _ ho).2
    unfold offset
    generalize_proofs he
    exact (Nat.find_spec he).2 r (mem_range.mpr hr)
  · unfold offset
    generalize_proofs he
    exact Nat.find_min' he ⟨mem_range.mpr hr,fun j hj => (h j (mem_range.mp hj)).1⟩

private theorem best_offset (H : ℕ) (w : ℕ → ℕ) :
    (best (score H (levels H) w) (offsetCount H-1)).val.1 = offset H w := by
  have hp := offsetCount_pos H
  obtain ⟨hl,he,hm⟩ := best_spec (score H (levels H) w) (offsetCount H-1)
  rw [he] at hm
  simp only [score_val] at hm
  exact first_min H w _ (by omega) (fun j hj => hm j (by omega))

variable {h b : ℕ}

/-- Cache the number of levels and common offset before entering the
ticket loops. -/
def layout (p : Profile h b) : Code (ℕ × ℕ) := do
  let l ← height p.H
  let n ← periodAt (l-1)
  let r ← best (score p.H l p.w) (n-1)
  return (l,r.1)

theorem layout_val (p : Profile h b) : (layout p).val = (levels p.H,p.r) := by
  simp only [layout,Code.val_bind,Code.val_pure,(height_spec _).1,periodAt_val,
    ← offsetCount.eq_def,best_offset,Profile.r]

theorem layout_time (p : Profile h b) :
    (layout p).time ≤ (h+1)*(h*(6*h+12)+4)+2*h+8 := by
  have hl := level_bound p
  have ha := p.ht
  have hn : offsetCount p.H ≤ h+1 := by
    by_cases hp : 1 < p.H
    · exact (offsetCount_lt hp).le.trans (by omega)
    · have hz : levels p.H = 0 := Nat.eq_zero_of_le_zero (levels_le (by rw [period_zero]; omega))
      simp [offsetCount,hz]
  have hu : (offsetCount p.H-1)+1 ≤ h+1 := by have := offsetCount_pos p.H; omega
  have hs : ∀ r, (score p.H (levels p.H) p.w r).time ≤ h*(6*h+12)+1 := by
    intro r
    exact (score_time _ _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul ha (by omega)) _)
  have ht := (best_time _ _ _ hs).trans (Nat.mul_le_mul_right _ hu)
  have hh := (height_spec p.H).2
  simp only [layout,Code.time_bind,Code.time_pure,(height_spec _).1,periodAt_time,periodAt_val,
    ← offsetCount.eq_def]
  rw [show h*(6*h+12)+1+3 = h*(6*h+12)+4 by omega] at ht
  omega

structure Meta (p : Profile h b) where
  L : ℕ
  r : ℕ
  levels_eq : L = levels p.H
  offset_eq : r = p.r

def metadata (p : Profile h b) (x : {x // x = (layout p).val}) : Meta p :=
  ⟨x.1.1,x.1.2,congrArg Prod.fst (x.2.trans (layout_val p)),
    congrArg Prod.snd (x.2.trans (layout_val p))⟩

end DFVS.RamTicket
