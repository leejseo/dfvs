import DFVS.Algorithm
import DFVS.Lift

/-! Counting visits of Algorithm 1, including unsuccessful tickets. Each call
to Solve is charged once. A weight can depend on the concrete input state
and guessed layer of that call. Erasing the counter recovers Solve exactly. -/
namespace DFVS
open Finset
noncomputable section

variable {V : Type*} {H r i a c h b : ℕ}

theorem walk_meter {α : Type*} (f : ℕ → α → α) (g : ℕ → α × ℕ → α × ℕ)
    (ha : a ∈ starts H r i) (hc : c ≤ H) (u : ℕ)
    (ok : ∀ j ∈ starts H r i, j ∈ Icc a c →
      stop H r i j ≤ c ∧ ∀ y,
      (g j y).1 = f j y.1 ∧ (g j y).2 ≤ y.2 + (stop H r i j + 1 - j) * u)
    (m : ℕ) (y : α × ℕ) :
    (walk H r i a g m c y).1 = walk H r i a f m c y.1 ∧
      (walk H r i a g m c y).2 ≤ y.2 + (c+1-a)*u := by
  have h1 := (mem_starts.mp ha).1
  induction m generalizing c y with
  | zero => simp [walk]
  | succ m ih =>
    simp only [walk]
    split
    case isFalse => exact ⟨rfl,Nat.le_add_right _ _⟩
    rename_i h
    let j := locate H r i c
    obtain ⟨hj,hmem⟩ := locate_spec (r := r) (i := i) (mem_Icc.mpr ⟨h1.trans h,hc⟩)
    obtain ⟨hjc,hend⟩ := mem_Icc.mp hmem
    have haj : a ≤ j := le_of_not_gt fun hh => (stop_lt hj ha hh).not_ge (h.trans hend)
    obtain ⟨he,hstep⟩ := ok j hj (mem_Icc.mpr ⟨haj,hjc⟩)
    obtain ⟨out,charge⟩ := hstep y
    rw [le_antisymm he hend] at charge
    change j ≤ c at hjc
    have ok' : ∀ k ∈ starts H r i, k ∈ Icc a (j-1) →
        stop H r i k ≤ j-1 ∧ ∀ y,
        (g k y).1 = f k y.1 ∧ (g k y).2 ≤ y.2 + (stop H r i k + 1 - k) * u := by
      intro k hk hkm
      obtain ⟨hak,hkj⟩ := mem_Icc.mp hkm
      exact ⟨Nat.le_sub_one_of_lt (stop_lt hk hj (by omega)),
        (ok k hk (mem_Icc.mpr ⟨hak,by omega⟩)).2⟩
    obtain ⟨hout,hcost⟩ := ih (by omega) ok' (g j y)
    rw [out] at hout
    refine ⟨hout,hcost.trans ((Nat.add_le_add_right charge _).trans_eq ?_)⟩
    rw [add_assoc,← add_mul,show c+1-j+(j-1+1-a) = c+1-a by omega]

namespace Profile
variable [Fintype V] [DecidableEq V] (p : Profile h b)
variable (G : V → V → Prop) (W : Finset V)

abbrev Cost (V : Type*) := ℕ → ℕ → Finset V → St V → ℕ

def metered (q : p.Ticket) (fee : Cost V) : ℕ → ℕ → Finset V → St V × ℕ → St V × ℕ
  | 0, j, L, y => (p.leaf G W q.2.1 j L y.1, y.2 + fee 0 j L y.1)
  | i+1, a, L, y =>
    let z := (y.1,y.2 + fee (i+1) a L y.1)
    if hi : i ∈ range (levels p.H) then
      if ha : a ∈ starts p.H p.r (i+1) then
        let parts := p.select G W i a (p.masks W q.1 i) L y.1 (q.2.2 ⟨i,hi⟩ ⟨a,ha⟩)
        let c := stop p.H p.r (i+1) a
        walk p.H p.r i a (fun j => metered q fee i j (parts j)) (c+1-a) c z
      else z
    else z

def Bounded (fee : Cost V) (u : ℕ) :=
  ∀ i, i ≤ levels p.H → ∀ a ∈ starts p.H p.r i, ∀ L x, fee i a L x ≤ u

theorem metered_spec (q : p.Ticket) {fee : Cost V} {u : ℕ} (bound : p.Bounded fee u)
    (hi : i ≤ levels p.H) (ha : a ∈ starts p.H p.r i) (L : Finset V) (y : St V × ℕ) :
    (p.metered G W q fee i a L y).1 = p.solve G W q i a L y.1 ∧
    (p.metered G W q fee i a L y).2 ≤ y.2 + (stop p.H p.r i a+1-a)*((i+1)*u) := by
  induction i generalizing a L y with
  | zero =>
    simpa only [metered,solve,stop_zero ha,Nat.add_sub_cancel_left,zero_add,one_mul,true_and]
      using Nat.add_le_add_left (bound 0 hi a ha L y.1) y.2
  | succ i ih =>
    let c := stop p.H p.r (i+1) a
    have hc : c ≤ p.H := (stop_bounds ha).2
    have hac : a ≤ c := (stop_bounds ha).1
    have hir : i ∈ range (levels p.H) := mem_range.mpr hi
    let parts := p.select G W i a (p.masks W q.1 i) L y.1 (q.2.2 ⟨i,hir⟩ ⟨a,ha⟩)
    let z := (y.1,y.2 + fee (i+1) a L y.1)
    have hstep := walk_meter (fun j => p.solve G W q i j (parts j))
      (fun j => p.metered G W q fee i j (parts j)) (starts_nested (Nat.le_succ i) ha)
      hc ((i+1)*u) (fun j hj hjc => ⟨interval_nested (Nat.le_succ i) ha hj hjc,
        ih (by omega) hj (parts j)⟩) (c+1-a) z
    simp only [metered,solve,dif_pos hir,dif_pos ha]
    refine ⟨hstep.1,hstep.2.trans ?_⟩
    change y.2 + fee (i+1) a L y.1 + (c+1-a)*((i+1)*u) ≤ y.2 + (c+1-a)*((i+1+1)*u)
    rw [Nat.succ_mul (i+1),mul_add]
    have := (bound (i+1) hi a ha L y.1).trans (Nat.le_mul_of_pos_left u
      (show 0 < c+1-a by omega))
    omega

end Profile
end
end DFVS
