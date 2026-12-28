import DFVS.RamLoad
import DFVS.RamSolveValid
import DFVS.RamDisjoint

/-!
# From the arc list to a minimum feedback vertex set

The input consists of n, a linked list of pairs of vertex indices,
and k. The list may contain repetitions and loops. The output is
either failure or a table of n bits. No solution, enumeration of the
vertices, split plan or subroutine is part of the input.
-/
namespace DFVS.Indexed
open Compression

def oracleFree : Subroutine := fun d W b => d.disjoint W b

theorem oracleFree_spec : Subroutine.Spec oracleFree 104 :=
  fun _ _ _ => Data.disjoint_spec

variable (n : ℕ) (es : List (Fin n × Fin n)) (k : ℕ)

/-- Reuse the list of numbered vertices as the root dictionary. -/
def dfvs : Code (Option (Mask (Fin n))) := do
  let d ← (Data.load n es).certify Data.Valid (Data.load_valid n es)
  @Data.solveValid _ d.property.dictionary _ d.val d.property oracleFree k

def relation (u v : Fin n) := (u,v) ∈ es

def bound (n m k : ℕ) := 2^(k*logStar k+264*(k+1))*(n+m+1)

theorem dfvs_spec :
    Minimum (relation n es) k ⟨(dfvs n es k).val.map read,(dfvs n es k).time⟩ ∧
    (dfvs n es k).time ≤ bound n es.length k := by
  let z := ((Data.load n es).certify Data.Valid (Data.load_valid n es)).val
  have hl := Code.certify_spec (Data.load n es) Data.Valid (Data.load_valid n es)
  have he : z.val = (Data.load n es).val := hl.1
  have hr : z.val.rel = relation n es := he ▸ Data.load_rel n es
  have hv : z.val.vol ≤ n+es.length+1 := by rw [he]; exact Data.load_vol _ _
  have hdict : z.property.dictionary = (inferInstance : Fintype (Fin n)) := Subsingleton.elim _ _
  have hw := z.property.solveValid_spec oracleFree_spec k
  simp only [dfvs,Code.val_bind,Code.time_bind,hl.2]
  dsimp only [z] at hdict
  rw [hdict]
  have ht := Data.load_time n es
  constructor
  · rw [← hr]
    exact hw.1
  · let e := k*logStar k+263*(k+1)
    have hq : (z.val.solveValid z.property oracleFree k).time ≤ 2^e*(n+es.length+1) :=
      hw.2.trans (Nat.mul_le_mul_left _ hv)
    have hp : 32*(n+es.length+1) ≤ 2^e*(n+es.length+1) := by
      apply Nat.mul_le_mul_right
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ e by unfold e; omega)
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show e+1 ≤ k*logStar k+264*(k+1) by unfold e; omega)))
    rw [pow_succ,mul_right_comm]
    unfold z at hq
    omega

/-- Both correctness and the deadline concern the first halt of the same
program. The clock in this statement is not a register of the machine. -/
theorem first_halt :
    ∃ t ≤ bound n es.length k, ∃ ans : Option (Mask (Fin n)),
      Code.next^[t] (.run (dfvs n es k) .nil) = .done ans ∧
      (∀ i < t, ∀ y, Code.next^[i] (.run (dfvs n es k) .nil) ≠ .done y) ∧
      (∀ X, ans = some X → (read X).card ≤ k ∧ FVS (relation n es) (read X) ∧
        ∀ Y, FVS (relation n es) Y → (read X).card ≤ Y.card) ∧
      (ans = none → ∀ Y, Y.card ≤ k → ¬ FVS (relation n es) Y) := by
  obtain ⟨⟨⟨hy,hn⟩,hm⟩,ht⟩ := dfvs_spec n es k
  have hf := (dfvs n es k).first
  refine ⟨_,ht,_,hf.1,hf.2,fun X he => ?_,fun he => hn (by simp [he])⟩
  have eq : (dfvs n es k).val.map read = some (read X) := by simp [he]
  exact ⟨(hy _ eq).1,(hy _ eq).2,hm _ eq⟩

theorem linear (h : 0 < n + es.length) :
    (dfvs n es k).time ≤ 2^(k*logStar k+265*(k+1))*(n+es.length) := by
  refine (dfvs_spec n es k).2.trans ?_
  unfold bound
  refine (Nat.mul_le_mul_left _ (show n+es.length+1 ≤ 2*(n+es.length) by omega)).trans ?_
  rw [← mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end DFVS.Indexed
