import DFVS.RamSolve

/-!
# Sharing the child vertex list with its finite-type dictionary

A recursive call passes a finite-type dictionary to the polymorphic
subroutine. The vertex list just computed by induce already enumerates
the child. We give this very list to the dictionary with proofs of
completeness and absence of duplicates. This avoids evaluating a
separate filter of the parent enumeration in a strict implementation.
The refinement preserves all call, step and return transitions.
-/
namespace DFVS.Indexed

namespace Code
variable {α : Type}

/-- Refine the return type by a proved postcondition. The return value
and every primitive action retain their original data. -/
def certify : {α : Type} → (p : Code α) → (P : α → Prop) → P p.val → Code (Subtype P)
  | _, .ret x, _, h => .ret ⟨x,h⟩
  | _, .step f, P, h => .step fun _ => certify (f ()) P h
  | _, .call q k, P, h =>
    .call (certify q (fun y => y = q.val) rfl) fun y =>
      certify (k y.val) P (by rw [y.property]; exact h)

theorem certify_spec (p : Code α) (P : α → Prop) (h : P p.val) :
    (p.certify P h).val.val = p.val ∧ (p.certify P h).time = p.time := by
  induction p with
  | ret => exact ⟨rfl,rfl⟩
  | step f ih =>
    rw [certify,val_step,time_step,time_step]
    exact ⟨(ih () P h).1,congrArg Nat.succ (ih () P h).2⟩
  | call q k ih j =>
    let y := (certify q (fun y => y = q.val) rfl).val
    have hy := y.property
    have a : P (k y.val).val := by rw [hy]; exact h
    have hv := j y.val P a
    change ((k y.val).certify P a).val.val = (k q.val).val ∧
      (q.certify (fun y => y = q.val) rfl).time + ((k y.val).certify P a).time + 1 =
        q.time + (k q.val).time + 1
    rw [hv.1,hv.2,(ih (fun y => y = q.val) rfl).2,hy]
    exact ⟨rfl,rfl⟩

end Code

namespace Data
variable {V : Type} {d : Data V}

/-- The underlying multiset is represented by exactly the input list. -/
@[instance_reducible] def Valid.dictionary (hd : d.Valid) : Fintype V where
  elems := ⟨d.vs,hd.verts.nodup⟩
  complete x := hd.verts.all x

def searchValid (f : Subroutine) :
    ℕ → {V : Type} → [Fintype V] → [DecidableEq V] →
      (d : Data V) → d.Valid → ℕ → Code (Option (Mask V))
  | 0, _, _, _, _, _, _ => pure none
  | t+1, _, _, _, d, hd, k =>
    if d.vs.isEmpty then pure (some zero)
    else do
      let r ← d.split k
      match r with
      | none => return none
      | some p =>
        let left ← (d.induce p.A).certify Valid (hd.induce _)
        let right ← (d.induce p.B).certify Valid (hd.induce _)
        let l ← @searchValid f t _ left.property.dictionary _ left.val left.property p.budget
        let b ← @searchValid f t _ right.property.dictionary _ right.val right.property p.budget
        d.join f k p l b

variable [Fintype V] [DecidableEq V] {k c : ℕ} {f : Subroutine}

def solveValid (d : Data V) (hd : d.Valid) (f : Subroutine) (k : ℕ) :
    Code (Option (Mask V)) := do
  let n ← Code.size d.vs
  let m ← Code.size d.es
  searchValid f (n+m+k+1) d hd k

theorem searchValid_eq (f : Subroutine) (t : ℕ) (hd : d.Valid) (k : ℕ) :
    (searchValid f t d hd k).val = (search f t d k).val ∧
    (searchValid f t d hd k).time = (search f t d k).time := by
  induction t generalizing V k with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [searchValid,search]
    split
    · exact ⟨rfl,rfl⟩
    simp only [Code.val_bind,Code.time_bind]
    cases he : (d.split k).val with
    | none => exact ⟨rfl,rfl⟩
    | some p =>
      have child (A : Mask V) :
          let z := ((d.induce A).certify Valid (hd.induce A)).val
          let l := @searchValid f t _ z.property.dictionary _ z.val z.property p.budget
          let r := search f t (d.induce A).val p.budget
          l.val = r.val ∧ l.time = r.time := by
        let z := ((d.induce A).certify Valid (hd.induce A)).val
        have hf : z.property.dictionary = (inferInstance : Fintype ↥(read A)) :=
          Subsingleton.elim _ _
        have eq : z.val = (d.induce A).val := (Code.certify_spec _ _ _).1
        have h := @ih _ z.val z.property.dictionary _ z.property p.budget
        change (@searchValid f t _ z.property.dictionary _ z.val z.property p.budget).val = _ ∧
          (@searchValid f t _ z.property.dictionary _ z.val z.property p.budget).time = _
        rw [h.1,h.2,hf,eq]
        exact ⟨rfl,rfl⟩
      have l := child p.A
      have b := child p.B
      dsimp only at l b
      simp only [Code.val_bind,Code.time_bind,l.1,l.2,b.1,b.2,(Code.certify_spec _ _ _).2,and_self]

theorem solveValid_eq (hd : d.Valid) (f : Subroutine) (k : ℕ) :
    (d.solveValid hd f k).val = (d.solve f k).val ∧
    (d.solveValid hd f k).time = (d.solve f k).time := by
  simp only [solveValid,solve,Code.val_bind,Code.time_bind,Code.val_size]
  obtain ⟨hv,ht⟩ := searchValid_eq f (d.vs.length+d.es.length+k+1) hd k
  rw [hv,ht]
  exact ⟨rfl,rfl⟩

theorem Valid.solveValid_spec (hd : d.Valid) (hf : Subroutine.Spec f c) (k : ℕ) :
    Compression.Minimum d.rel k
      ⟨(d.solveValid hd f k).val.map read,(d.solveValid hd f k).time⟩ ∧
    (d.solveValid hd f k).time ≤ 2^(k*logStar k + (2*c+55)*(k+1))*d.vol := by
  rw [(solveValid_eq hd f k).1,(solveValid_eq hd f k).2]
  exact hd.solve_spec hf k

end Data
end DFVS.Indexed
