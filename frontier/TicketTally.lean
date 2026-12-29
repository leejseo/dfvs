import TicketFields

/-! # Skipping all unselected layers in every row prefix -/
namespace DFVS.Flat.TicketQuery.Seek
open Finset
variable {h b w i m j a : ℕ} {p : Profile h b}

def extra (p : Profile h b) (i j : ℕ) :=
  if j = 1 then 0 else if i+1 = levels p.H then 0
  else if j%period (i+1) = p.r%period (i+1) then 1 else 0

def item (p : Profile h b) (i j : ℕ) :=
  if j%period i = p.r%period i then p.w j + extra p i j else 0

def suffix (p : Profile h b) (i j m : ℕ) := ∑ k ∈ Icc j m, item p i k

def initial (r i : ℕ) := if r%period i = 0 then period i else r%period i

def Closed (p : Profile h b) (i m : ℕ) :=
  m ≤ p.H ∧ (m = p.H ∨ m+1 ∈ starts p.H p.r (i+1))

theorem initial_ok (r i : ℕ) : 1 ≤ initial r i ∧ initial r i ≤ period i ∧
    initial r i % period i = r % period i := by
  unfold initial
  split
  · rename_i he
    exact ⟨period_pos _,le_rfl,by rw [he,Nat.mod_self]⟩
  · exact ⟨Nat.pos_of_ne_zero (by assumption),(Nat.mod_lt _ (period_pos _)).le,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (period_pos _))⟩

theorem item_gap {k : ℕ} (hj : j%period i = p.r%period i) (hk : j < k)
    (ht : k < j+period i) : item p i k = 0 := by
  apply if_neg
  intro he
  have hmm : (j-j)%period i = (k-j)%period i :=
    Nat.ModEq.sub_right le_rfl hk.le (hj.trans he.symm)
  rw [Nat.mod_eq_of_lt (show k-j < period i by omega),Nat.sub_self,Nat.zero_mod] at hmm
  omega

theorem suffix_initial (p : Profile h b) (i m : ℕ) :
    suffix p i 1 m = suffix p i (initial p.r i) m := by
  obtain ⟨lo,up,eq⟩ := initial_ok p.r i
  symm
  refine sum_subset (Icc_subset_Icc lo le_rfl) ?_
  intro k hk h
  rw [mem_Icc] at hk h
  apply if_neg
  intro he
  have hmm : (k-k)%period i = (initial p.r i-k)%period i :=
    Nat.ModEq.sub_right le_rfl (by omega) (he.trans eq.symm)
  rw [Nat.mod_eq_of_lt (show initial p.r i-k < period i by omega),
    Nat.sub_self,Nat.zero_mod] at hmm
  omega

theorem suffix_step (hj : j%period i = p.r%period i) (hm : j ≤ m) :
    suffix p i j m = p.w j + extra p i j + suffix p i (j+period i) m := by
  have he : Icc j m = insert j (Icc (j+1) m) := by
    ext
    simp;omega
  have eq : suffix p i (j+period i) m = suffix p i (j+1) m := by
    refine sum_subset (Icc_subset_Icc (Nat.add_le_add_left (period_pos _) _) le_rfl) ?_
    intro k hk h
    rw [mem_Icc] at hk h
    exact item_gap hj hk.1 (by omega)
  rw [eq,suffix,suffix,he,sum_insert (by simp),item,if_pos hj]

theorem suffix_bound (p : Profile h b) (i : ℕ) (hm : m ≤ p.H) :
    suffix p i 1 m ≤ 2 * p.count i := by
  unfold Profile.count anchor
  rw [mul_sum]
  refine le_trans (sum_le_sum_of_subset
    (Icc_subset_Icc le_rfl hm : Icc 1 m ⊆ Icc 1 p.H)) (sum_le_sum ?_)
  intro j hj
  have := p.pos _ hj
  unfold item extra
  split_ifs <;> omega

theorem count_starts (p : Profile h b) (i : ℕ) (hm : m ≤ p.H) :
    (∑ a ∈ starts p.H p.r (i+1), if a ≤ m then 1 else 0) =
    ∑ a ∈ Icc 1 m, if a ∈ starts p.H p.r (i+1) then 1 else 0 := by
  rw [← card_filter,← card_filter]
  congr 1
  ext a
  simp only [mem_filter,mem_Icc,mem_starts]
  grind

theorem count_widths (hc : Closed p i m) :
    (∑ a ∈ starts p.H p.r (i+1), if a ≤ m then p.sizeAt i a else 0) =
    ∑ j ∈ Icc 1 m, if j%period i = p.r%period i then p.w j else 0 := by
  let f := fun j => if j%period i = p.r%period i then p.w j else 0
  let g := fun j => if j ≤ m then f j else 0
  have eq : (∑ j ∈ Icc 1 p.H, g j) = ∑ j ∈ Icc 1 m, f j := by
    unfold g
    rw [← sum_filter,show ((Icc 1 p.H).filter (· ≤ m)) = Icc 1 m by
      ext;have := hc.1;simp;omega]
  rw [← eq,← interval_sum p.H p.r (i+1) g]
  refine sum_congr rfl fun a ha => ?_
  split
  next h =>
    have hstop : stop p.H p.r (i+1) a ≤ m := by
      rcases hc.2 with e|e
      · exact (stop_bounds ha).2.trans_eq e.symm
      exact Nat.le_of_lt_succ (stop_lt ha e (by omega))
    exact sum_congr rfl fun j hj => (if_pos ((mem_Icc.mp hj).2.trans hstop)).symm
  next h =>
    exact (sum_eq_zero fun j hj => if_neg (show ¬j ≤ m by have := mem_Icc.mp hj;omega)).symm

theorem tally (hi : i < levels p.H) (hc : Closed p i m) (hm : 1 ≤ m) :
    rowWords p i m = 1 + suffix p i (initial p.r i) m := by
  have eq (a : ℕ) : (if a ≤ m then 1+p.sizeAt i a else 0) =
      (if a ≤ m then 1 else 0) + (if a ≤ m then p.sizeAt i a else 0) := by
    split <;> simp
  have one : (∑ j ∈ Icc 1 m, if j = 1 then 1 else 0) = 1 := by simp [hm]
  simp only [rowWords,eq,sum_add_distrib,count_starts _ _ hc.1,count_widths hc]
  rw [← suffix_initial,suffix,← sum_add_distrib]
  conv => rhs; lhs; rw [← one]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have lo := (mem_Icc.mp hj).1
  have up := (mem_Icc.mp hj).2.trans hc.1
  have nested (h : j%period (i+1) = p.r%period (i+1)) :
      j%period i = p.r%period i := by
    rw [← Nat.mod_mod_of_dvd j (period_dvd (Nat.le_succ i)),h,
      Nat.mod_mod_of_dvd _ (period_dvd (Nat.le_succ i))]
  simp only [mem_starts,lo,up,true_and,item,extra]
  split_ifs <;> omega

theorem zero (p : Profile h b) (i : ℕ) : rowWords p i 0 = 0 :=
  sum_eq_zero fun _ ha => if_neg (not_le_of_gt (mem_starts.mp ha).1)

theorem row_le (p : Profile h b) (i m : ℕ) : rowWords p i m ≤ rowWords p i p.H := by
  exact sum_le_sum fun a ha => by
    rw [if_pos (mem_starts.mp ha).2.1]
    split <;> omega

theorem accumulated (p : Profile h b) : ∑ i ∈ range (levels p.H), p.count i ≤ 2*h :=
  (sum_anchor_le p.H p.w).trans_eq (by rw [p.sw])

end DFVS.Flat.TicketQuery.Seek
