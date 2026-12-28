import DFVS.RamScc

/-! # Register ranges and row pointers in both SCC searches -/
namespace DFVS.RamScc
open Finset Function
variable {N : Type*} {A : N → List N} {c : Config N} {V : List N}

/-- Every pending cursor still points into its own immutable row. -/
def Linked (A : N → List N) (c : Config N) :=
  ∀ x R, (x,R) ∈ c.stack → R <:+ A x

variable [DecidableEq N]

theorem Linked.test (h : Linked A c) (v : N) : Linked A (test A v c) := by
  unfold RamScc.test
  split
  · exact h
  intro x R hmem
  rcases List.mem_cons.mp hmem with he | hm
  · cases he
    exact ⟨[],rfl⟩
  exact h _ _ hm

theorem Linked.step (h : Linked A c) : Linked A (step A c) := by
  obtain ⟨s,k,L,S⟩ := c
  cases S with
  | nil =>
    cases L with
    | nil => exact h
    | cons v L => exact Linked.test (by simp [Linked]) _
  | cons p S =>
    obtain ⟨x,R⟩ := p
    cases R with
    | nil => exact fun y T hm => h y T (List.mem_cons_of_mem _ hm)
    | cons v R =>
      apply Linked.test
      intro y T hm
      rcases List.mem_cons.mp hm with he|hm
      · cases he
        exact (List.suffix_cons _ _).trans (h x _ (List.mem_cons_self ..))
      exact h y T (List.mem_cons_of_mem _ hm)

theorem clock_linked (A : N → List N) (V : List N) (t : ℕ) :
    Linked A (clock A t (start V)) := by
  rw [clock_eq]
  induction t with
  | zero => simp [Linked,start]
  | succ t ih => rw [iterate_succ_apply']; exact ih.step

/-- Bank indices and cell counts at an arbitrary tick, including idle
ticks and the full row pointer stored at discovery. -/
structure Safe (A : N → List N) (n m : ℕ) (c : Config N) : Prop where
  roots : c.next + c.roots.length = n
  increment : c.roots ≠ [] → c.next + 1 ≤ n
  stack : c.stack.length + c.work.out.length ≤ n
  label : ∀ x, c.work.tag x ≤ n
  pointers : ∀ x R, (x,R) ∈ c.stack → R <:+ A x ∧ R.length ≤ m

variable [Fintype N] {n m : ℕ}

theorem safe (hV : V.length = n) (hn : n = Fintype.card N)
    (ha : ∑ x, (A x).length ≤ m) (t : ℕ) : Safe A n m (clock A t (start V)) := by
  obtain ⟨hr,hs,hl⟩ := clock_bounds V A t
  rw [hV] at hr hl
  refine ⟨hr,?_,hs.trans_eq hn.symm,hl,?_⟩
  · intro h
    have := List.length_pos_of_ne_nil h
    omega
  · intro x R hm
    have he := clock_linked A V t x R hm
    have hrow : (A x).length ≤ ∑ y, (A y).length :=
      single_le_sum (f := fun y => (A y).length) (fun _ _ => Nat.zero_le _) (mem_univ x)
    exact ⟨he,he.length_le.trans (hrow.trans ha)⟩

theorem safe_passes {G : N → N → Prop} {B : N → List N}
    (hn : n = Fintype.card N) (h : Rows V A B G m) (t : ℕ) :
    let f := pass V B n m
    Safe B n m (clock B t (start V)) ∧
    Safe A n m (clock A t (start f.work.out)) :=
  ⟨safe (h.length.trans hn.symm) hn h.rev_len t,
    safe (passes hn h).2.1 hn h.fwd_len t⟩

universe u
theorem table_prefix {N E : Type u} [DecidableEq N] [Fintype N]
    (g : Flow.Network N E) (f : E → ℕ) {L K : List E} (h : K <+: L) :
    (∑ x, ((tables g f K).fwd x).length) ≤ 2*L.length ∧
    (∑ x, ((tables g f K).rev x).length) ≤ 2*L.length := by
  have hlen := Nat.mul_le_mul_left 2 h.length_le
  exact ⟨(tables_spec g f K).fwd_len.trans hlen,(tables_spec g f K).rev_len.trans hlen⟩

end DFVS.RamScc
