import DFVS

/-! Regression proofs on edge cases. They use the public output
specifications, independently of the choice of finite enumerations. -/
open DFVS DFVS.Compression Finset

example : (dfvs (fun _ _ : Empty => False) 0).out = some ∅ := by
  have h := (theorem2 (fun _ _ : Empty => False) 0).1.1
  cases e : (dfvs (fun _ _ : Empty => False) 0).out with
  | none => exact (h.2 e ∅ le_rfl (fun v => isEmptyElim v)).elim
  | some X => rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero (h.1 X e).1)]

example : (dfvs (fun _ _ : Unit => True) 0).out = none := by
  rw [no_answer_iff]
  rintro ⟨X,hc,h⟩
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)] at h
  exact notMem_empty () (loop_forced h trivial)

example : (dfvs (fun _ _ : Unit => True) 1).out = some {()} := by
  have h := (theorem2 (fun _ _ : Unit => True) 1).1.1
  cases e : (dfvs (fun _ _ : Unit => True) 1).out with
  | none =>
    exact (h.2 e univ (by simp) (fun v p => p.left (mem_univ _))).elim
  | some X =>
    have hh := (h.1 X e).2
    congr 1
    ext v
    exact iff_of_true (loop_forced hh trivial) (by simp)

example : (dfvs (fun x y : Bool => x ≠ y) 0).out = none := by
  rw [no_answer_iff]
  rintro ⟨X,hc,h⟩
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)] at h
  have f : Pos (fun x y : Bool => x ≠ y) ∅ false true :=
    .single ⟨notMem_empty _,by decide,notMem_empty _⟩
  exact h false (f.trans (.single ⟨notMem_empty _,by decide,notMem_empty _⟩))

/-- Parallel loop identities must both be removed. -/
example : (dfas (fun _ : Bool => ()) (fun _ => ()) 1).out = none := by
  have h := (corollary10 (fun _ : Bool => ()) (fun _ => ()) 1).1
  cases e : (dfas (fun _ : Bool => ()) (fun _ => ()) 1).out with
  | none => rfl
  | some D =>
    obtain ⟨hc,hf⟩ := h.1 D e
    have hall : D = univ := eq_univ_of_forall fun i => by
      by_contra hi
      exact hf () (.single ⟨notMem_empty _,⟨i,hi,rfl,rfl⟩,notMem_empty _⟩)
    simp [hall] at hc

/-- The adjacency-list scan distinguishes zero-length reachability from a return. -/
example : (Scan.run (V := Bool) (fun _ => []) ∅ [true]).seen = {true} ∧
    (Scan.positive (V := Bool) (fun _ => []) ∅ [true]).seen = ∅ := by decide

/-- Two live arcs return to the source. Deleting the other endpoint blocks both. -/
example : let A : Bool → List Bool := fun u => [!u]
    true ∈ (Scan.positive A ∅ [true]).seen ∧
    true ∉ (Scan.positive A {false} [true]).seen ∧
    (Scan.run A ∅ [false]).scans = 4 := by decide
