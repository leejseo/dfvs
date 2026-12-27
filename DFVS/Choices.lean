import DFVS.Profile
import Mathlib.Data.Fintype.Sigma

/-! A ticket specifies one branch of the algorithm. Every field is a finite
index into choices available at that step, including the nested subsets,
partitions and the important separators. Invalid indices abort a choice.
The ticket type is independent of the graph and its unknown solution. -/
namespace DFVS
open Finset
noncomputable section

variable {V : Type*} {h b n m : ℕ}

def cap (d s : ℕ) := min (8^(d+s)) (2^(d+s+1) * (2*(d+s)).choose s)

namespace Profile

variable (p : Profile h b)

def count (i : ℕ) := anchor p.H p.r p.w i
def sizeAt (i a : ℕ) := levelS p.H p.r p.w i a
def budgetAt (i a : ℕ) := levelD p.H p.r p.z i a
def optionsAt (i a : ℕ) := if a = 1 then 1 else cap (p.budgetAt i a) (p.sizeAt i a)

abbrev Masks := ∀ i : ↥(range (levels p.H - 1)), Fin ((p.count i).choose (p.count (i.val+1)))
abbrev Cuts := ∀ j : ↥(Icc 1 p.H), Fin (4^(p.z j))
abbrev Split (i a : ℕ) :=
  Fin (p.optionsAt i a) × (Fin (p.sizeAt i a) → Fin (period (i+1)))
abbrev Plan := ∀ i : ↥(range (levels p.H)), ∀ a : ↥(starts p.H p.r (i.val+1)), p.Split i a
abbrev Ticket := p.Masks × (p.Cuts × p.Plan)

theorem masks_card : Fintype.card p.Masks = nestedProduct p.H p.r p.w := by
  unfold Masks
  rw [Fintype.card_pi]
  unfold nestedProduct
  rw [← prod_coe_sort (range (levels p.H - 1))]
  apply prod_congr rfl
  intro i _
  exact Fintype.card_fin _

theorem split_card (i a : ℕ) :
    Fintype.card (p.Split i a) = intervalFactor cap p.H p.r p.w p.z i a := by
  unfold Split
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  rfl

theorem ticket_card : Fintype.card p.Ticket = nestedProduct p.H p.r p.w *
    branchProduct cap p.H p.r p.w p.z := by
  unfold Ticket
  rw [Fintype.card_prod, masks_card,Fintype.card_prod]
  congr 1
  unfold Cuts Plan branchProduct
  rw [Fintype.card_pi,Fintype.card_pi]
  congr 1
  · simp only [Fintype.card_fin]
    exact prod_coe_sort _ (fun j => 4 ^ p.z j)
  · rw [← prod_coe_sort (range (levels p.H)) (fun i =>
      ∏ a ∈ starts p.H p.r (i+1), intervalFactor cap p.H p.r p.w p.z i a)]
    apply prod_congr rfl
    intro i _
    rw [Fintype.card_pi]
    simp only [split_card]
    exact prod_coe_sort _ (intervalFactor cap p.H p.r p.w p.z i)

theorem ticket_bound :
    2^(2*h+b) * Fintype.card p.Ticket ≤ 2^(b*logStar h + 24*(h+b)) := by
  rw [ticket_card,← mul_assoc]
  exact sharp_branching_le (fun _ _ _ => min_le_right _ _) p.pos p.ht p.sw.le p.sz

theorem ticket_coarse :
    2^(2*h+b) * Fintype.card p.Ticket ≤ 2^(3*b*logStar h + 24*(h+b)) := by
  rw [ticket_card,← mul_assoc]
  exact coarse_branching_le (fun _ _ _ => min_le_left _ _) p.pos p.ht p.sw.le p.sz

end Profile

abbrev Branch (h b : ℕ) := Σ p : Profile h b, p.Ticket

theorem branch_card_le {N : ℕ} (hu : ∀ p : Profile h b, 2^(2*h+b) * Fintype.card p.Ticket ≤ N) :
    Fintype.card (Branch h b) ≤ N := by
  unfold Branch
  rw [Fintype.card_sigma]
  by_cases hem : (univ : Finset (Profile h b)).Nonempty
  · obtain ⟨p,_,hp⟩ := univ.exists_max_image (fun q : Profile h b => Fintype.card q.Ticket) hem
    refine (sum_le_card_nsmul _ _ _ hp).trans ?_
    rw [card_univ, nsmul_eq_mul,Nat.cast_id]
    exact (Nat.mul_le_mul_right _ Profile.card_le).trans (hu p)
  · rw [not_nonempty_iff_eq_empty.mp hem,sum_empty]
    exact Nat.zero_le _

theorem branches_sharp (h b : ℕ) :
    Fintype.card (Branch h b) ≤ 2^(b*logStar h + 24*(h+b)) :=
  branch_card_le Profile.ticket_bound

theorem branches_coarse (h b : ℕ) :
    Fintype.card (Branch h b) ≤ 2^(3*b*logStar h + 24*(h+b)) :=
  branch_card_le Profile.ticket_coarse

/-- Fixed indexing of an explicitly finite choice set. -/
def orderOf (S : Finset V) : ↥S ≃ Fin S.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe S)

def pick (F : Finset (Finset V)) (j : ℕ) : Finset V :=
  if h : j < F.card then ((orderOf F).symm ⟨j,h⟩).val else ∅

theorem pick_exists {F : Finset (Finset V)} {Y : Finset V} (hY : Y ∈ F) (hc : F.card ≤ n) :
    ∃ j : Fin n, pick F j = Y := by
  let t := orderOf F ⟨Y,hY⟩
  refine ⟨⟨t,lt_of_lt_of_le t.isLt hc⟩,?_⟩
  unfold pick
  rw [dif_pos t.isLt]
  exact congrArg Subtype.val ((orderOf F).symm_apply_apply ⟨Y,hY⟩)

variable [DecidableEq V]

def part (S : Finset V) (a : ℕ) (f : Fin n → Fin m) (j : ℕ) :=
  S.filter fun v => if hv : v ∈ S then
    let k := orderOf S ⟨v,hv⟩
    if hk : k.val < n then a + (f ⟨k,hk⟩).val = j else False
    else False

theorem part_exists {S : Finset V} {a : ℕ} (ρ : V → ℕ)
    (hc : S.card = n) (hf : ∀ v ∈ S, a ≤ ρ v ∧ ρ v < a+m) :
    ∃ f : Fin n → Fin m, ∀ j, part S a f j = S.filter (fun v => ρ v = j) := by
  subst n
  let val (k : Fin S.card) := (orderOf S).symm k
  let f (k : Fin S.card) : Fin m := ⟨ρ (val k) - a, by
    have := hf (val k) (val k).2
    omega⟩
  refine ⟨f,fun j => ?_⟩
  ext v
  by_cases hv : v ∈ S
  · have ha := (hf v hv).1
    simp only [part,mem_filter,dif_pos hv,dif_pos (orderOf S ⟨v,hv⟩).isLt,f,val]
    change (v ∈ S ∧ a + (ρ ((orderOf S).symm (orderOf S ⟨v,hv⟩)) - a) = j) ↔ _
    rw [Equiv.symm_apply_apply,Nat.add_sub_of_le ha]
  · simp [part,hv]

end
end DFVS
