import DFVS.RamDivide
import DFVS.RamRestoreBase

/-! # Accounting for calls on indexed induced subgraphs -/

namespace DFVS.Indexed
open Finset Recursive

abbrev Subroutine := {V : Type} → [Fintype V] → [DecidableEq V] →
  Data V → Mask V → ℕ → Code (Option (Mask V))

def Subroutine.Spec (f : Subroutine) (c : ℕ) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], DataDisjoint c (f (V := V))

namespace Budget

def coefficient (c k : ℕ) :=
  2^(k*logStar k + (2*c+30)*(k+1)) * (k+1)^3

def cost (c k n : ℕ) := coefficient c k * n

variable {q : Graph} {p : Plan q} {k : ℕ}

theorem covers (c k n : ℕ) : (k+1)^3*n ≤ cost c k n :=
  Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

theorem volume (c k n : ℕ) : n ≤ cost c k n :=
  (Nat.le_mul_of_pos_left n (show 0 < (k+1)^3 by positivity)).trans (covers c k n)

theorem doubles (c k : ℕ) : 2*coefficient c k ≤ coefficient c (k+1) := by
  unfold coefficient
  rw [← mul_assoc,← pow_succ']
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  apply Nat.pow_le_pow_right (by decide)
  have e : k*logStar k ≤ (k+1)*logStar (k+1) := Nat.mul_le_mul (Nat.le_succ k) (logStar_mono (Nat.le_succ k))
  rw [Nat.mul_succ (2*c+30) (k+1)]
  omega

theorem children (c : ℕ) (h : Good q k p) :
    2 * (cost c p.budget p.left.size + cost c p.budget p.right.size) ≤ cost c k q.size := by
  unfold cost
  rw [← mul_add]
  rcases h.2.2 with ⟨he,hhalf⟩ | ⟨he,_⟩
  · rw [he,mul_left_comm]
    exact Nat.mul_le_mul_left _ hhalf
  · rw [← mul_assoc,← he]
    exact Nat.mul_le_mul (doubles _ _) (child_size h.2.1.1)

theorem decrease (h : Good q k p) {t : ℕ} (ht : q.size+k < t+1) (hn : 0 < q.size) :
    p.left.size + p.budget < t ∧ p.right.size + p.budget < t := by
  have he : p.left.size+p.right.size ≤ q.size := child_size h.2.1.1
  rcases h.2.2 with ⟨_,_⟩|⟨_,_⟩ <;> omega

theorem restore (c k n j : ℕ) (hj : j ≤ 6*(k+1)^2) :
    2^(k*logStar k + (2*c+30)*(k+1))*(j+1)*n ≤ 7*cost c k n := by
  have hm : (k+1)^2 ≤ (k+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp : 0 < (k+1)^2 := by positivity
  have hl : j+1 ≤ 7*(k+1)^3 := by omega
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)).trans_eq
    (by unfold cost coefficient; ring)

theorem merge (c k n : ℕ) (hn : 0 < n) {a b s r i j l t : ℕ}
    (hab : 2*(a+b) ≤ cost c k n) (hs : s ≤ 2^16*(k+1)^3*(n+1))
    (hr : r ≤ 64*cost c k (n+1)) (hi : i ≤ 16*(n+1)) (hj : j ≤ 16*(n+1))
    (hl : l ≤ 2^20*a+1) (ht : t ≤ 2^20*b+1) :
    s + (i + (j + (l + (t + r + 1) + 1) + 1) + 1) + 1 ≤ 2^20*cost c k n + 1 := by
  have hv := volume c k n
  have h₂ : cost c k (n+1) ≤ 2*cost c k n := by
    unfold cost
    rw [mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [mul_assoc] at hs
  have hf := covers c k (n+1)
  omega

theorem final (c k n : ℕ) :
    2*n + 4 + (2^20*cost c k n + 1) ≤ 2^(k*logStar k+(2*c+55)*(k+1))*(n+1) := by
  have hv := volume c k (n+1)
  have hl : cost c k n ≤ cost c k (n+1) := Nat.mul_le_mul_left _ (Nat.le_succ n)
  refine le_trans (b := 2^21 * cost c k (n+1)) (by omega) ?_
  unfold cost coefficient
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  have hh : k+1 ≤ 2^k := Nat.lt_two_pow_self
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

end Budget

open Compression

/-- Combining the two successful child solutions with the local
separator gives a small input to the restoration program. -/
theorem reassemble {q : Graph} [DecidableEq q.V] {k : ℕ} {p : Plan q} (h : Good q k p)
    {X : Finset p.left.V} {Y : Finset p.right.V}
    (hx : X.card ≤ p.budget ∧ FVS p.left.G X)
    (hy : Y.card ≤ p.budget ∧ FVS p.right.G Y) :
    let W := p.S ∪ Recursive.promote p.A X ∪ Recursive.promote p.B Y
    FVS q.G W ∧ W.card ≤ 6*(k+1)^2 := by
  refine ⟨combine h.2.1 (subset_union_left.trans subset_union_left)
    (promoted_solution hx.2 (subset_union_right.trans subset_union_left))
    (promoted_solution hy.2 subset_union_right),?_⟩
  have hs := h.1
  have hb : p.budget ≤ k := h.2.2.elim (fun h => h.1.le)
    (fun h => (Nat.le_succ _).trans h.1.le)
  have h₁ := card_union_le (p.S ∪ Recursive.promote p.A X) (Recursive.promote p.B Y)
  have h₂ := card_union_le p.S (Recursive.promote p.A X)
  rw [promote_card] at h₁ h₂
  have hs' : k+1 ≤ (k+1)^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

namespace Data
variable {V : Type} [Fintype V] {d : Data V} {k : ℕ}

def Accept (d : Data V) (k : ℕ) (r : Option (Mask V)) :=
  Minimum d.rel k ⟨r.map read,0⟩

theorem reject (no : ¬ d.graph.Yes k) : d.Accept k none :=
  ⟨⟨fun _ e => by contradiction,fun _ X hx hf => no ⟨X,hx,hf⟩⟩,fun _ e => by contradiction⟩

theorem Accept.impossible (h : d.Accept k none) : ¬ d.graph.Yes k := by
  rintro ⟨X,hx,hf⟩
  exact h.1.2 rfl X hx hf

theorem Accept.success {X : Mask V} (h : d.Accept k (some X)) :
    (read X).card ≤ k ∧ FVS d.rel (read X) :=
  h.1.1 _ rfl

theorem nil_spec (hd : d.Valid) (he : d.vs = []) : d.Accept k (some zero) := by
  have no (x : V) : False := List.not_mem_nil (he ▸ hd.verts.all x)
  refine ⟨⟨?_,fun h => by contradiction⟩,?_⟩
  · intro X hx
    cases hx
    exact ⟨by simp,fun v => (no v).elim⟩
  · intro X hx Y _
    cases hx
    simp

theorem nil_iff (hd : d.Valid) : d.vs = [] ↔ d.graph.size = 0 := by
  have hh := hd.vol
  rw [Data.vol] at hh
  constructor
  · intro h
    have he : d.es = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e _
      exact List.not_mem_nil (h ▸ hd.verts.all e.1)
    simp [he,h] at hh
    omega
  intro h
  exact List.length_eq_zero_iff.mp (by omega)

end Data
end DFVS.Indexed
