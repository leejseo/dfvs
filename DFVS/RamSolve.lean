import DFVS.RamSolveJoin

/-!
# Recursive control of the indexed DFVS program

Testing for an empty vertex list reads its head tag. This is the only
input test before the split call. Both induced graphs keep the original
addresses. The recursion depth is bounded by the input counts and the
budget. No procedure receives the mathematical quantities used to
bound time.
-/
namespace DFVS.Indexed.Data
open Recursive Compression

/-- Two calls on smaller graphs, followed by a call on the parent.
All graph restrictions, promotions and mask writes are subprograms. -/
def search (f : Subroutine) :
    ℕ → {V : Type} → [Fintype V] → [DecidableEq V] →
      Data V → ℕ → Code (Option (Mask V))
  | 0, _, _, _, _, _ => pure none
  | t+1, _, _, _, d, k =>
    if d.vs.isEmpty then pure (some zero)
    else do
      let r ← d.split k
      match r with
      | none => return none
      | some p =>
        let left ← d.induce p.A
        let right ← d.induce p.B
        let l ← search f t left p.budget
        let b ← search f t right p.budget
        d.join f k p l b

variable {V : Type} [Fintype V] [DecidableEq V]
  {d : Data V} {f : Subroutine} {c k : ℕ}

/-- The two counting scans provide enough fuel for every root-to-leaf
path. The budget contributes to the depth when a child may have the
same size as its parent. -/
def solve (d : Data V) (f : Subroutine) (k : ℕ) : Code (Option (Mask V)) := do
  let n ← Code.size d.vs
  let m ← Code.size d.es
  search f (n+m+k+1) d k

theorem search_spec (hf : Subroutine.Spec f c) (t : ℕ) (hd : d.Valid)
    (ht : d.graph.size + k < t) :
    d.Accept k (search f t d k).val ∧
    (search f t d k).time ≤ 2^20*Budget.cost c k d.graph.size + 1 := by
  induction t generalizing V k with
  | zero => omega
  | succ t ih =>
    rw [search]
    split
    next he =>
      exact ⟨nil_spec hd (List.isEmpty_iff.mp he),Nat.le_add_left _ _⟩
    next ne =>
      have hn : 0 < d.graph.size := Nat.pos_of_ne_zero
        (fun he => ne (List.isEmpty_iff.mpr ((nil_iff hd).mpr he)))
      have hs := hd.split_time k
      rw [hd.vol] at hs
      obtain ⟨no,ok⟩ := hd.split_spec k
      rw [Code.val_bind,Code.time_bind]
      cases he : (d.split k).val with
      | none =>
        refine ⟨reject (no he),?_⟩
        have h₂ : Budget.cost c k (d.graph.size+1) ≤ 2 * Budget.cost c k d.graph.size := by
          unfold Budget.cost
          rw [mul_left_comm 2]
          exact Nat.mul_le_mul_left _ (by omega)
        rw [mul_assoc] at hs
        have := Budget.covers c k (d.graph.size+1)
        have := Budget.volume c k d.graph.size
        simp only [Code.time_pure]
        omega
      | some p =>
        have hg := ok p he
        obtain ⟨hl,hb⟩ := Budget.decrease hg ht hn
        have h₁ : (d.induce p.A).val.graph.size+p.budget < t := by
          rw [induce_graph]
          exact hl
        have h₂ : (d.induce p.B).val.graph.size+p.budget < t := by
          rw [induce_graph]
          exact hb
        obtain ⟨al,tl⟩ := ih (hd.induce p.A) h₁
        obtain ⟨ar,tr⟩ := ih (hd.induce p.B) h₂
        rw [induce_graph] at tl tr
        obtain ⟨aj,tj⟩ := hd.join_spec (hf V) hg al ar
        have il := d.induce_time p.A
        have ir := d.induce_time p.B
        rw [hd.vol] at tj il ir
        simp only [Code.val_bind,Code.time_bind]
        exact ⟨aj,Budget.merge c k _ hn (Budget.children c hg) hs tj il ir tl tr⟩

theorem Valid.solve_spec (hd : d.Valid) (hf : Subroutine.Spec f c) (k : ℕ) :
    Minimum d.rel k ⟨(d.solve f k).val.map read,(d.solve f k).time⟩ ∧
    (d.solve f k).time ≤ 2^(k*logStar k + (2*c+55)*(k+1))*d.vol := by
  have hv := hd.vol
  change d.vs.length + d.es.length + 1 = d.graph.size + 1 at hv
  have ht : d.graph.size+k < d.vs.length+d.es.length+k+1 := by omega
  obtain ⟨hm,hc⟩ := search_spec hf _ hd ht
  simp only [solve,Code.val_bind,Code.val_size,Code.time_bind,Code.time_size]
  refine ⟨hm,?_⟩
  rw [hd.vol]
  exact le_trans (by omega) (Budget.final c k d.graph.size)

end DFVS.Indexed.Data
