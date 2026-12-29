import DFVS.RamRecBase
import DFVS.RamDivideBounds

/-! # Stack, depth and parameter bounds at every control transition -/
namespace DFVS.Indexed.RecControl
variable {R V : Type} {F K : ℕ}

theorem fork_bounds {t : Task V} {p : Parent V} {a : Task p.L} {b : Task p.R}
    (h : branch t = .fork p a b) :
    p.task = t ∧ 0 < t.fuel ∧
    a.fuel + 1 = t.fuel ∧ b.fuel + 1 = t.fuel ∧
    a.k = p.plan.budget ∧ b.k = p.plan.budget ∧ p.plan.budget ≤ t.k := by
  unfold branch at h
  split at h
  · contradiction
  rename_i ht
  split at h
  · contradiction
  cases he : t.split.val with
  | none => rw [he] at h; contradiction
  | some q =>
    rw [he] at h
    cases h
    let _ := t.ty
    let _ := t.eq
    have hk := Data.split_budget (k := t.k) t.hd he
    have h1 : t.fuel-1+1 = t.fuel := by omega
    exact ⟨rfl,by omega,h1,h1,rfl,rfl,hk⟩

def Stack.Safe (F K : ℕ) : {V : Type} → Stack R V → Prop
  | _, .base => True
  | _, .left p b s =>
    p.task.fuel + s.height ≤ F ∧ p.task.k ≤ K ∧ p.plan.budget ≤ K ∧
    b.fuel + (s.height+1) ≤ F ∧ b.k ≤ K ∧ s.Safe F K
  | _, .right p _ s =>
    p.task.fuel + s.height ≤ F ∧ p.task.k ≤ K ∧ p.plan.budget ≤ K ∧ s.Safe F K

def Machine.Safe (F K : ℕ) : Machine R → Prop
  | .enter t s => t.fuel + s.height ≤ F ∧ t.k ≤ K ∧ s.Safe F K
  | .ret _ s => s.height ≤ F ∧ s.Safe F K
  | .done _ => True

theorem Machine.Safe.height {m : Machine R} (h : m.Safe F K) : m.height ≤ F := by
  cases m with
  | enter t s => exact (Nat.le_add_left _ _).trans h.1
  | ret _ _ => exact h.1
  | done _ => exact Nat.zero_le _

theorem Machine.Safe.advance {m : Machine R} (h : m.Safe F K) : (tick m).Safe F K := by
  cases m with
  | done _ => trivial
  | enter t s =>
    obtain ⟨ht,hk,hs⟩ := h
    rw [tick]
    cases he : branch t with
    | leaf x => exact ⟨(Nat.le_add_left _ _).trans ht,hs⟩
    | fork p a b =>
      obtain ⟨hp,_,ha,hb,ka,kb,hp'⟩ := fork_bounds he
      simp only [Machine.Safe,Stack.Safe,Stack.height,hp]
      exact ⟨by omega,ka.trans_le (hp'.trans hk),ht,hk,hp'.trans hk,by omega,
        kb.trans_le (hp'.trans hk),hs⟩
  | ret x s =>
    cases s with
    | base => trivial
    | left p b s =>
      obtain ⟨_,ht,hk,hp,hb,kb,hs⟩ := h
      exact ⟨hb,kb,ht,hk,hp,hs⟩
    | right p a s =>
      obtain ⟨hh,_,_,_,hs⟩ := h
      exact ⟨(Nat.le_succ _).trans hh,hs⟩

theorem safe (t : Task R) (i : ℕ) : (tick^[i] (start t)).Safe t.fuel t.k := by
  induction i with
  | zero => exact ⟨le_rfl,le_rfl,trivial⟩
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.advance

theorem height_bound (t : Task R) (i : ℕ) :
    (tick^[i] (start t)).height ≤ t.fuel := (safe t i).height

end DFVS.Indexed.RecControl
