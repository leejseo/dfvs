import DFVS.Choices
import DFVS.Pool

/-! An ordered traversal of child intervals, the nested set choices and the
bottom layer transitions. The traversal consumes one unit of fuel per child. -/
namespace DFVS
open Finset

variable {V : Type*} {h b H r i a c : ℕ}

/-- The rightmost start at or before c. Below the root, round down to
the prescribed residue, using 1 when there is no positive match. -/
def locate (H r i c : ℕ) : ℕ :=
  if 1 ≤ c ∧ c ≤ H then
    if i < levels H ∧ r % period i ≤ c then
      let t := period i
      let u := r % t
      max 1 (u + t * ((c-u) / t))
    else 1
  else 0

private theorem locate_max (hc : c ∈ Icc 1 H) :
    locate H r i c ∈ starts H r i ∧ locate H r i c ≤ c ∧
    ∀ a ∈ starts H r i, a ≤ c → a ≤ locate H r i c := by
  have ⟨hc1,hcH⟩ := mem_Icc.mp hc
  rw [locate, if_pos ⟨hc1,hcH⟩]
  split
  · rename_i h
    let t := period i
    let u := r % t
    let b := u + t * ((c-u) / t)
    have hu : u ≤ c := h.2
    have hb : b ≤ c := by
      have := Nat.mul_div_le (c-u) t
      unfold b
      omega
    change max 1 b ∈ starts H r i ∧ max 1 b ≤ c ∧
      ∀ a ∈ starts H r i, a ≤ c → a ≤ max 1 b
    refine ⟨?_,max_le hc1 hb,?_⟩
    · rcases le_total b 1 with h1|h1
      · rw [max_eq_left h1]
        exact one_mem_starts (hc1.trans hcH) r i
      rw [max_eq_right h1]
      exact mem_starts.mpr ⟨h1,hb.trans hcH,.inr ⟨h.1,by simp [b,u,t]⟩⟩
    · intro a ha hac
      rcases (mem_starts.mp ha).2.2 with rfl|⟨_,hr⟩
      · exact le_max_left ..
      have he : u + t * (a / t) = a := by
        change a % t = u at hr
        rw [← hr, Nat.mod_add_div]
      have hd : a / t ≤ (c-u) / t := by
        apply (Nat.le_div_iff_mul_le (show 0 < t from period_pos i)).mpr
        rw [mul_comm]
        omega
      exact le_max_of_le_right (he.ge.trans (Nat.add_le_add_left (Nat.mul_le_mul_left t hd) u))
  · rename_i h
    refine ⟨one_mem_starts (hc1.trans hcH) r i,hc1,?_⟩
    intro a ha hac
    rcases (mem_starts.mp ha).2.2 with rfl|⟨hi,hr⟩
    · exact le_rfl
    exact False.elim (h ⟨hi,hr ▸ (Nat.mod_le _ _).trans hac⟩)

theorem locate_spec (hc : c ∈ Icc 1 H) :
    locate H r i c ∈ starts H r i ∧ c ∈ Icc (locate H r i c) (stop H r i (locate H r i c)) := by
  obtain ⟨hl,hlc,hmax⟩ := locate_max (r := r) (i := i) hc
  obtain ⟨a,⟨ha,hc'⟩,_⟩ := interval_unique r i hc
  have ⟨hac,hend⟩ := mem_Icc.mp hc'
  have he : locate H r i c = a := le_antisymm
    (le_of_not_gt fun h => (stop_lt ha hl h).not_ge (hlc.trans hend)) (hmax a ha hac)
  rw [he]
  exact ⟨ha,hc'⟩

def walk {α : Type*} (H r i a : ℕ) (step : ℕ → α → α) : ℕ → ℕ → α → α
  | 0, _, x => x
  | m+1, c, x =>
    if a ≤ c then
      let j := locate H r i c
      walk H r i a step m (j-1) (step j x)
    else x

theorem walk_correct {α : Type*} {step : ℕ → α → α} (state : ℕ → α)
    (ha : a ∈ starts H r i) (hc : c ≤ H)
    (ok : ∀ j ∈ starts H r i, j ∈ Icc a c →
      stop H r i j ≤ c ∧ step j (state (stop H r i j)) = state (j-1))
    (m : ℕ) (hm : c+1-a ≤ m) (hac : a ≤ c+1) :
    walk H r i a step m c (state c) = state (a-1) := by
  have h1 := (mem_starts.mp ha).1
  induction m generalizing c with
  | zero =>
    rw [walk,show c = a-1 by omega]
  | succ m ih =>
    rw [walk]
    split
    case isFalse h => rw [show c = a-1 by omega]
    rename_i h
    let j := locate H r i c
    obtain ⟨hj,hmem⟩ := locate_spec (r := r) (i := i) (mem_Icc.mpr ⟨h1.trans h,hc⟩)
    obtain ⟨hjc,hend⟩ := mem_Icc.mp hmem
    have haj : a ≤ j := le_of_not_gt fun hh => (stop_lt hj ha hh).not_ge (h.trans hend)
    obtain ⟨he,hstep⟩ := ok j hj (mem_Icc.mpr ⟨haj,hjc⟩)
    rw [le_antisymm he hend] at hstep
    change walk H r i a step m (j-1) (step j (state c)) = _
    rw [hstep]
    change j ≤ c at hjc
    refine ih (by omega) ?_ (by omega) (by omega)
    intro k hk hkm
    obtain ⟨hak,hkj⟩ := mem_Icc.mp hkm
    exact ⟨Nat.le_sub_one_of_lt (stop_lt hk hj (by omega)),
      (ok k hk (mem_Icc.mpr ⟨hak,by omega⟩)).2⟩

noncomputable section
namespace Profile

variable (p : Profile h b)

def masks (W : Finset V) (q : p.Masks) : ℕ → Finset V
  | 0 => W
  | i+1 =>
    if hi : i ∈ range (levels p.H - 1) then
      pick ((masks W q i).powersetCard (p.count (i+1))) (q ⟨i,hi⟩).val
    else ∅

abbrev St (V : Type*) := Finset V × Finset V

variable [Fintype V] [DecidableEq V]

def leaf (G : V → V → Prop) (W : Finset V) (q : p.Cuts) (j : ℕ) (L : Finset V)
    (x : St V) : St V :=
  if hj : j ∈ Icc 1 p.H then
    let Z := pick (Cut.activeFilter G W x.1 L x.2 (p.z j)) (q ⟨j,hj⟩).val
    (x.1 ∪ Z, x.2 \ L)
  else x

end Profile

namespace Sweep
variable [Fintype V] [DecidableEq V] {G : V → V → Prop} {W : Finset V}
variable (s : Sweep G W b)

def state (j : ℕ) : Profile.St V := (s.C j, active W s.ρ j)

theorem masks_exist : ∃ q : s.profile.Masks, ∀ i, i < levels s.H →
    s.profile.masks W q i = s.sparse s.profile.r i := by
  let p := s.profile
  have aux (i : ↥(range (levels p.H - 1))) :
      ∃ k : Fin ((p.count i).choose (p.count (i.val+1))),
        pick ((s.sparse p.r i).powersetCard (p.count (i.val+1))) k.val = s.sparse p.r (i.val+1) := by
    apply pick_exists
    · exact mem_powersetCard.mpr ⟨s.sparse_anti _ (Nat.le_succ _),s.sparse_card _ _⟩
    rw [card_powersetCard,s.sparse_card]
    exact le_rfl
  choose q hq using aux
  refine ⟨q,?_⟩
  intro i hi
  induction i with
  | zero => exact (s.sparse_zero _).symm
  | succ i ih =>
    have him : i ∈ range (levels s.profile.H - 1) := mem_range.mpr (by
      change i < levels s.H - 1
      omega)
    rw [Profile.masks,dif_pos him,ih (by omega)]
    exact hq ⟨i,him⟩

theorem cuts_exist : ∃ q : s.profile.Cuts, ∀ j ∈ Icc 1 s.H,
    s.profile.leaf G W q j (layer W s.ρ j) (s.state j) = s.state (j-1) := by
  have aux (j : ↥(Icc 1 s.H)) :
      ∃ k : Fin (4^s.deletedSize j),
        pick (Cut.smallFilter G W (s.C j) (layer W s.ρ j) (active W s.ρ j) (s.deletedSize j))
          k.val = s.C (j.val-1) \ s.C j := by
    apply pick_exists
    · exact (Cut.smallFilter_spec (filter_subset _ _) (filter_subset _ _)).mpr ⟨s.step j (mem_Icc.mp j.2).1 (mem_Icc.mp j.2).2,
        (if_pos j.2).symm⟩
    · exact (card_filter_le _ _).trans Cut.pool_card
  choose q hq using aux
  refine ⟨q,?_⟩
  intro j hj
  have hj' : j ∈ Icc 1 s.profile.H := hj
  unfold Profile.leaf
  rw [dif_pos hj',Cut.activeFilter_eq]
  have e : active W s.ρ j \ layer W s.ρ j = active W s.ρ (j-1) := by
    ext v
    simp only [mem_sdiff,mem_active,mem_layer]
    have := (mem_Icc.mp hj).1
    by_cases hv : v ∈ W <;> simp [hv]
    omega
  exact Prod.ext (congrArg (s.C j ∪ ·) (hq ⟨j,hj⟩) |>.trans (s.deleted le_rfl)) e

end Sweep
end
end DFVS
