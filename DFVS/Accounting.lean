import DFVS.Meter
import DFVS.Pool
import DFVS.Reduction

/-!
Scan accounting for the disjoint algorithm. This is a cost model for
the paper's primitives, independent of the Lean evaluator. One scan is
charged n+m. Search uses a bounded minimum-cut query. The other terms
allow pairwise comparisons of sides and deduplication of candidate sets.
-/
namespace DFVS
open Finset Cut
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {h b a i n m : ℕ}

def scans (t : ℕ) (out : SearchResult V) : ℕ :=
  (out.calls+1) * (t+5) + (out.family.card+1)^2 +
  (out.family.card * 2^t + 1)^2 + (t+2)^2

theorem scans_le (G : V → V → Prop) (W S T U : Finset V) (t : ℕ) :
    scans t (smallSides G W S T U t) ≤ 2^(8*(t+1)) := by
  let res := smallSides G W S T U t
  let K := 2^(3*(t+1))
  obtain ⟨hf,hq,_⟩ := smallSides_spec (G := G) (W := W) (S := S) (T := T) (U := U) (p := t)
  change res.family.card ≤ 4^t at hf
  change res.calls+1 ≤ 2*4^t at hq
  have h4 : 2*4^t ≤ K := by
    rw [show (4:ℕ) = 2^2 by rfl,← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk : t+5 ≤ K := by
    calc
      _ ≤ 2^3 * (t+1) := by omega
      _ ≤ 2^3 * 2^t := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ = 2^(3+t) := (pow_add ..).symm
      _ ≤ K := Nat.pow_le_pow_right (by decide) (by omega)
  have hk' : t+2 ≤ K := by omega
  have hf' : res.family.card + 1 ≤ K := by
    have : 0 < (4:ℕ)^t := Nat.pow_pos (by decide)
    omega
  have he : res.family.card * 2^t + 1 ≤ K := by
    have ht := Nat.mul_le_mul_right (2^t) hf
    rw [← mul_pow,show (4:ℕ)*2 = 2^3 by rfl,← pow_mul] at ht
    have hpos : 0 < (2:ℕ)^(3*t) := Nat.pow_pos (by decide)
    have he : 2^(3*t+1) ≤ K := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at he
    omega
  have hp := Nat.mul_le_mul (hq.trans h4) hk
  rw [← sq] at hp
  change scans t res ≤ _
  unfold scans
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp
    (Nat.pow_le_pow_left hf' 2)) (Nat.pow_le_pow_left he 2)) (Nat.pow_le_pow_left hk' 2)).trans ?_
  rw [show K^2 + K^2 + K^2 + K^2 = 2^2 * K^2 by ring]
  unfold K
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

namespace Profile
variable (p : Profile h b)

def allowance (h b n m : ℕ) := 2^(8*(h+b+1)) * (n+m)

/-- Charge the binary search for the separator or candidate operation.
At a = 1 no candidate search is needed. -/
def tariff (G : V → V → Prop) (W : Finset V) (mask : ℕ → Finset V) (n m : ℕ) :
    Cost V
  | 0, j, L, x =>
      scans (p.z j) (activeSides (residual G x.1) W L ∅ x.2 (p.z j)) * (n+m)
  | i+1, j, L, x =>
      let t := p.budgetAt i j + p.sizeAt i j
      if j = 1 then n+m else
        scans t (activeSides (residual G x.1) W (L \ x.1) (x.2 ∩ mask i) ∅ t) * (n+m)

theorem tariff_le (G : V → V → Prop) (W : Finset V) (mask : ℕ → Finset V) (n m : ℕ) :
    p.Bounded (p.tariff G W mask n m) (allowance h b n m) := by
  intro i hi j hj L x
  have small (S T U : Finset V) (t : ℕ) (ht : t ≤ h+b) :
      scans t (activeSides (residual G x.1) W S T U t) * (n+m) ≤ allowance h b n m := by
    rw [activeSides_eq]
    exact Nat.mul_le_mul_right _ ((scans_le _ _ _ _ _ _).trans (Nat.pow_le_pow_right
      (by decide) (Nat.mul_le_mul_left _ (Nat.succ_le_succ ht))))
  cases i with
  | zero =>
    rw [starts_zero] at hj
    exact small _ _ _ _ (((single_le_sum (fun _ _ => Nat.zero_le _) hj).trans p.sz).trans
      (Nat.le_add_left ..))
  | succ i =>
    rw [tariff]
    split
    · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    apply small
    have he := Icc_subset_Icc (mem_starts.mp hj).1 (stop_bounds hj).2
    have hd : p.budgetAt i j ≤ b := (sum_le_sum_of_subset he).trans p.sz
    have hs : p.sizeAt i j ≤ h := by
      unfold sizeAt levelS
      refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset he).trans p.sw.le)
      intro k _
      split <;> simp
    omega

/-- One extra allowance at the start of a branch covers the setup of its
ticket and its final validity test. -/
def execute (G : V → V → Prop) (W : Finset V) (n m : ℕ) (q : p.Ticket) : St V × ℕ :=
  p.metered G W q (p.tariff G W (p.masks W q.1) n m)
    (levels p.H) 1 W ((∅,W),allowance h b n m)

theorem execute_spec (G : V → V → Prop) (W : Finset V) (n m : ℕ) (q : p.Ticket) (hh : 0 < h) :
    (p.execute G W n m q).1 = p.run G W q ∧
    (p.execute G W n m q).2 ≤ 2^(2*h) * allowance h b n m := by
  have h1 : 1 ≤ p.H := by
    by_contra! hx
    have he := p.sw
    rw [Icc_eq_empty_of_lt hx, sum_empty] at he
    omega
  have hx := p.metered_spec G W q (p.tariff_le G W (p.masks W q.1) n m)
    le_rfl (one_mem_starts h1 _ _) W ((∅,W),allowance h b n m)
  rw [stop_root h1, Nat.add_sub_cancel] at hx
  refine ⟨hx.1,hx.2.trans ?_⟩
  have hmul := Nat.mul_le_mul p.ht (Nat.succ_le_succ
    ((levels_le_logStar p.H).trans ((logStar_le_self p.H).trans p.ht)))
  change p.H*(levels p.H+1) ≤ h*(h+1) at hmul
  have hsq : 1 + p.H*(levels p.H+1) ≤ (h+1)^2 := by
    rw [sq,add_mul,one_mul]
    omega
  have hp : (h+1)^2 ≤ 2^(2*h) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
  simpa only [add_mul,one_mul,mul_assoc] using
    Nat.mul_le_mul_right (allowance h b n m) (hsq.trans hp)

end Profile

def totalWork (G : V → V → Prop) (W : Finset V) (b n m : ℕ) :=
  ∑ q : Branch W.card b, (q.1.execute G W n m q.2).2

theorem totalWork_le (G : V → V → Prop) (W : Finset V) (b n m : ℕ) (hw : W.Nonempty)
    (a : ℕ) (ha : 1 ≤ a) :
    totalWork G W b n m ≤ disjointTime a 34 W.card b n m := by
  have hc : Fintype.card (Branch W.card b) ≤ 2^(a*b*logStar W.card + 24*(W.card+b)) := by
    apply (branches_sharp _ _).trans
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ ha)) _)
  have hs : totalWork G W b n m ≤ Fintype.card (Branch W.card b) *
      (2^(2*W.card) * Profile.allowance W.card b n m) := by
    unfold totalWork
    apply (sum_le_card_nsmul _ _ _ (fun q _ =>
      (q.1.execute_spec G W n m q.2 (card_pos.mpr hw)).2)).trans
    rw [card_univ,nsmul_eq_mul,Nat.cast_id]
  refine hs.trans ((Nat.mul_le_mul_right _ hc).trans ?_)
  unfold Profile.allowance disjointTime
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end
end DFVS
