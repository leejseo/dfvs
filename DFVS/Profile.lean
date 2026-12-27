import DFVS.Layers
import DFVS.Branching
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.WellFounded

/-! Layer widths and separator sizes. Two sets of bar positions give an
injection of all admissible profiles into 2^(2h+b) outer choices. -/
namespace DFVS
open Finset
noncomputable section

structure Profile (h b : ℕ) where
  H : ℕ
  w : ℕ → ℕ
  z : ℕ → ℕ
  ht : H ≤ h
  pos : ∀ j ∈ Icc 1 H, 0 < w j
  sw : ∑ j ∈ Icc 1 H, w j = h
  sz : ∑ j ∈ Icc 1 H, z j ≤ b
  pad : ∀ j, j ∉ Icc 1 H → w j = 0 ∧ z j = 0

variable {h b H : ℕ}

theorem upto_succ (f : ℕ → ℕ) (i : ℕ) :
    ∑ j ∈ Icc 1 (i+1), f j = (∑ j ∈ Icc 1 i, f j) + f (i+1) := by
  have e : Icc 1 (i+1) = insert (i+1) (Icc 1 i) := by
    ext x
    simp only [mem_Icc,mem_insert]
    omega
  rw [e,sum_insert (by simp),Nat.add_comm]

namespace Profile

def bars (H : ℕ) (f : ℕ → ℕ) := (Icc 1 H).image fun j => ∑ k ∈ Icc 1 j, f k

private theorem bars_strict {f : ℕ → ℕ} (hf : ∀ j ∈ Icc 1 H, 0 < f j) :
    StrictMono (fun j : ↥(Icc 1 H) => ∑ k ∈ Icc 1 j.val, f k) := by
  intro i j hij
  have hi := (mem_Icc.mp i.2).1
  change i.val < j.val at hij
  have hs := sum_le_sum_of_subset (Icc_subset_Icc (le_refl 1) hij : Icc 1 (i.val+1) ⊆ Icc 1 j.val)
    (f := f)
  have hp := hf (i.val+1) (mem_Icc.mpr ⟨by omega,hij.trans_le (mem_Icc.mp j.2).2⟩)
  rw [upto_succ] at hs
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right hp) hs

private theorem bars_card {f : ℕ → ℕ} (hf : ∀ j ∈ Icc 1 H, 0 < f j) :
    (bars H f).card = H := by
  unfold bars
  rw [card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  exact fun i hi j hj e => congrArg Subtype.val
    ((bars_strict hf).injective (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) e)

private theorem bars_inj {f g : ℕ → ℕ} (hf : ∀ j ∈ Icc 1 H, 0 < f j)
    (hg : ∀ j ∈ Icc 1 H, 0 < g j) (e : bars H f = bars H g) :
    ∀ j ∈ Icc 1 H, f j = g j := by
  have hm := ((bars_strict hf).range_inj (bars_strict hg)).mp (by
    ext y
    have hy : y ∈ bars H f ↔ y ∈ bars H g := by rw [e]
    simpa [bars, Set.mem_range] using hy)
  have he (j : ℕ) (hj : j ≤ H) : ∑ k ∈ Icc 1 j, f k = ∑ k ∈ Icc 1 j, g k := by
    cases j with
    | zero => simp
    | succ j => exact congrFun hm ⟨j+1,mem_Icc.mpr ⟨by omega,hj⟩⟩
  rintro (_|j) hj
  · simp at hj
  have h := (mem_Icc.mp hj).2
  have hi := he (j+1) h
  rw [upto_succ,upto_succ,he j (by omega)] at hi
  exact Nat.add_left_cancel hi

private theorem bars_sub {f : ℕ → ℕ} {n : ℕ} (hf : ∀ j ∈ Icc 1 H, 0 < f j)
    (hs : ∑ j ∈ Icc 1 H, f j ≤ n) : bars H f ∈ (Icc 1 n).powerset := by
  apply mem_powerset.mpr
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact mem_Icc.mpr ⟨(hf j hj).trans_le (single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,le_rfl⟩)),
    (sum_le_sum_of_subset (Icc_subset_Icc le_rfl (mem_Icc.mp hj).2)).trans hs⟩

def code (p : Profile h b) : ↥(Icc 1 h).powerset × ↥(Icc 1 (h+b)).powerset :=
  (⟨bars p.H p.w,bars_sub p.pos p.sw.le⟩,
   ⟨bars p.H (fun j => p.z j + 1),bars_sub (fun _ _ => Nat.succ_pos _) (by
     rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,Nat.card_Icc,Nat.add_sub_cancel]
     have := p.ht
     have := p.sz
     omega)⟩)

theorem code_inj : Function.Injective (code (h := h) (b := b)) := by
  rintro ⟨H,w,z,ht,hp,hw,hz,hpad⟩ ⟨K,u,y,kt,kp,ku,ky,kpad⟩ e
  have ew : bars H w = bars K u := congrArg (fun x => x.1.val) e
  have ez : bars H (fun j => z j + 1) = bars K (fun j => y j + 1) :=
    congrArg (fun x => x.2.val) e
  have ek := (bars_card hp).symm.trans ((congrArg card ew).trans (bars_card kp))
  subst K
  have uw : w = u := by
    funext j
    by_cases hj : j ∈ Icc 1 H
    · exact bars_inj hp kp ew j hj
    exact (hpad j hj).1.trans (kpad j hj).1.symm
  have yz : z = y := by
    funext j
    by_cases hj : j ∈ Icc 1 H
    · exact Nat.succ.inj (bars_inj (fun _ _ => Nat.succ_pos _) (fun _ _ => Nat.succ_pos _) ez j hj)
    exact (hpad j hj).2.trans (kpad j hj).2.symm
  subst u y
  rfl

instance : Fintype (Profile h b) := Fintype.ofInjective code code_inj

theorem card_le : Fintype.card (Profile h b) ≤ 2^(2*h+b) := by
  refine (Fintype.card_le_of_injective code code_inj).trans ?_
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_powerset, card_powerset,
    Nat.card_Icc, Nat.card_Icc, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def r (p : Profile h b) := offset p.H p.w
end Profile

namespace Sweep

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop}
  {W : Finset V} (s : Sweep G W b)

def width (j : ℕ) : ℕ := (layer W s.ρ j).card

def deletedSize (j : ℕ) : ℕ :=
  if j ∈ Icc 1 s.H then (s.C (j-1) \ s.C j).card else 0

theorem deletion_sum {a c : ℕ} (ha : 1 ≤ a) (hac : a ≤ c) (hc : c ≤ s.H) :
    ∑ j ∈ Icc a c, s.deletedSize j = (s.C (a-1) \ s.C c).card := by
  induction c, hac using Nat.le_induction with
  | base => simp [deletedSize, ha, hc]
  | succ c hac ih =>
    rw [sum_Icc_succ_top (by omega), ih (by omega), deletedSize,
      if_pos (mem_Icc.mpr ⟨by omega,hc⟩), Nat.add_sub_cancel]
    have h₁ := s.deleted_card hac
    have h₂ := s.deleted_card (a := c+1) (le_refl (c+1))
    rw [Nat.add_sub_cancel] at h₂
    have h₃ := s.deleted_card (a := a) (c := c+1) (by omega)
    omega

theorem width_sum : ∑ j ∈ Icc 1 s.H, s.width j = W.card := by
  unfold width layer
  rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
  exact fun v hv => mem_Icc.mpr ⟨s.positive v hv, s.bounded v hv⟩

/-- The admissible outer choice induced by the successful sweep. -/
def profile : Profile W.card b where
  H := s.H
  w := s.width
  z := s.deletedSize
  ht := s.height
  pos j hj := card_pos.mpr (s.layers j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
  sw := s.width_sum
  sz := by
    by_cases hh : 1 ≤ s.H
    · rw [s.deletion_sum le_rfl hh le_rfl, s.start, sdiff_empty]
      exact s.budget
    · rw [Icc_eq_empty_of_lt (lt_of_not_ge hh), sum_empty]
      exact Nat.zero_le _
  pad j hj := by
    refine ⟨card_eq_zero.mpr (eq_empty_of_forall_notMem ?_), if_neg hj⟩
    intro v hv
    obtain ⟨hvW,rfl⟩ := mem_layer.mp hv
    exact hj (mem_Icc.mpr ⟨s.positive v hvW,s.bounded v hvW⟩)

/-- Terminals lying in the selected residue class of a given level. -/
def sparse (r i : ℕ) : Finset V := W.filter fun v => s.ρ v % period i = r % period i

theorem sparse_zero (r : ℕ) : s.sparse r 0 = W := by
  simp [sparse, Nat.mod_one]

theorem sparse_anti (r : ℕ) : Antitone (s.sparse r) := by
  intro i l h v hv
  obtain ⟨hv,hmod⟩ := mem_filter.mp hv
  apply mem_filter.mpr
  refine ⟨hv,?_⟩
  rw [← Nat.mod_mod_of_dvd (s.ρ v) (period_dvd h), hmod, Nat.mod_mod_of_dvd _ (period_dvd h)]

theorem sparse_count (r i a c : ℕ) :
    (block W s.ρ a c ∩ s.sparse r i).card =
      ∑ j ∈ Icc a c, if j % period i = r % period i then s.width j else 0 := by
  unfold width layer
  rw [← sum_filter, sum_card_fiberwise_eq_card_filter]
  congr 1
  ext v
  simp only [mem_inter, mem_block, sparse, mem_filter, mem_Icc]
  exact ⟨fun ⟨⟨hv,hac⟩,_,hm⟩ => ⟨hv,hac,hm⟩, fun ⟨hv,hac,hm⟩ => ⟨⟨hv,hac⟩,hv,hm⟩⟩

theorem sparse_card (r i : ℕ) : (s.sparse r i).card = anchor s.H r s.width i := by
  have hsub : s.sparse r i ⊆ block W s.ρ 1 s.H := by
    intro v hv
    have hv' := (mem_filter.mp hv).1
    exact mem_block.mpr ⟨hv', s.positive v hv', s.bounded v hv'⟩
  unfold anchor
  rw [← s.sparse_count, inter_eq_right.mpr hsub]

end Sweep
end
end DFVS
