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

/-- The prescribed residue is 2 modulo 4, with a separate first interval. -/
example : [locate 10 2 1 0, locate 10 2 1 1, locate 10 2 1 5, locate 10 2 1 6,
    locate 10 2 1 10, locate 10 2 2 10] = [0,1,2,6,10,1] := by
  have hi : levels 10 ≤ 2 := levels_le (by decide)
  have lo : 1 < levels 10 := by
    by_contra! h
    exact (by decide : ¬ 10 ≤ period 1) ((le_period_levels _).trans (period_mono h))
  have level : levels 10 = 2 := by omega
  simp only [locate,level]
  decide

/-- Two parallel arcs contribute two visits but only one adjacent pair. -/
example : let arcs := [(false,true), (false,true), (true,false), (false,false)]
    let r := Arcs.collapse Prod.fst Prod.snd arcs
    r.1.card = 3 ∧ r.2 = 4 := by decide
