import Trial

/-!
# Returning from a subtree

The vertex address is the return site. A one in that cell says we just
tried keeping the vertex, a zero that we tried deleting it. Undoing a
deletion restores both the table entry and the unused unit of budget.
-/
namespace DFVS.Flat.Search
open Cslib.WordRAM Indexed.Relax
variable {n w k d r i : ℕ} {es : List (Fin n × Fin n)} {X : Finset (Fin n)}
  {z : Machine}

private theorem fresh (v : Fin n) (hx : Above (v.val+1) X) : labels X v = 1 := by
  have hv : v ∉ X := fun h => (Nat.not_succ_le_self _) (hx v h)
  simp [labels,hv]

theorem exhausted (hw : Bounds w n es.length) (v : Fin n) (hx : Above (v.val+1) X)
    (hz : Back es k d 0 v.val X z) :
    To w z.pc z.data (Back es k d 0 (v.val+1) X) 5 := by
  obtain ⟨M,a,b,u,hm,rfl⟩ := hz
  have he := (hm.get v).trans (fresh v hx)
  refine no (c := .eq 3 6) (j := 45) rfl (show v.val+2 ≠ n+2 by omega) ?_
  refine inc rfl (hw.last.of_le (by omega)) ?_
  refine loadA rfl he ?_
  refine no (c := .eq 4 0) (j := 42) rfl (by decide : (1:ℕ) ≠ 0) ?_
  refine yes (c := .eq 9 0) (j := 34) rfl rfl ?_
  exact To.stop ⟨M,_,_,_,hm,rfl⟩

theorem descend (hw : Bounds w n es.length) (v : Fin n) (hx : Above (v.val+1) X)
    (hr : Fits w (r+1)) (hz : Back es k d (r+1) v.val X z) :
    To w z.pc z.data (Ready es k d r (insert v X)) 8 := by
  obtain ⟨M,a,b,u,hm,rfl⟩ := hz
  have he := (hm.get v).trans (fresh v hx)
  refine no (c := .eq 3 6) (j := 45) rfl (show v.val+2 ≠ n+2 by omega) ?_
  refine inc rfl (hw.last.of_le (by omega)) ?_
  refine loadA rfl he ?_
  refine no (c := .eq 4 0) (j := 42) rfl (by decide : (1:ℕ) ≠ 0) ?_
  refine no (c := .eq 9 0) (j := 34) rfl (Nat.succ_ne_zero r) ?_
  refine putZero rfl ?_
  refine takeOne rfl (hr.of_le (by omega)) ?_
  refine jump (j := 12) rfl ?_
  have hm' := hm.set v 0
  rw [← labels_insert] at hm'
  exact To.stop ⟨_,_,_,_,_,hm',rfl⟩

theorem restore (hw : Bounds w n es.length) (v : Fin n) (hx : Above (v.val+1) X)
    (hr : Fits w (r+1)) (hz : Back es k d r v.val (insert v X) z) :
    To w z.pc z.data (Back es k d (r+1) (v.val+1) X) 7 := by
  obtain ⟨M,a,b,u,hm,rfl⟩ := hz
  have he : M (v.val+3) = 0 := by rw [hm.get]; simp [labels]
  refine no (c := .eq 3 6) (j := 45) rfl (show v.val+2 ≠ n+2 by omega) ?_
  refine inc rfl (hw.last.of_le (by omega)) ?_
  refine loadA rfl he ?_
  refine yes (c := .eq 4 0) (j := 42) rfl rfl ?_
  refine putOne rfl ?_
  refine giveOne rfl hr ?_
  refine jump (j := 34) rfl ?_
  have hm' := hm.set v 1
  rw [labels_insert,Function.update_idem,← fresh v hx,Function.update_eq_self] at hm'
  rw [fresh v hx] at hm'
  exact To.stop ⟨_,_,_,_,hm',rfl⟩

/-- A successful leaf or a full return to the parent. -/
def Subtree (es : List (Fin n × Fin n)) (k d r i : ℕ) (X : Finset (Fin n)) : Post :=
  fun z => (∃ Y, Ext i r X Y ∧ Solved es Y z) ∨
    ¬Found es i r X ∧ Back es k d r i X z

def treeTime (n m i r : ℕ) := (work n m+6*n+3+15*i)*leaves i r

theorem treeTime_zero (n m i : ℕ) :
    treeTime n m i 0 + 5 ≤ treeTime n m (i+1) 0 := by
  simp only [treeTime,leaves_zero,Nat.mul_one]
  omega

theorem treeTime_succ (n m i r : ℕ) :
    treeTime n m i (r+1) + (8 + (treeTime n m i r + 7)) ≤
      treeTime n m (i+1) (r+1) := by
  unfold treeTime
  rw [leaves,Nat.mul_succ 15]
  simp only [Nat.mul_add,Nat.add_mul]
  have := leaves_pos i r
  omega

end DFVS.Flat.Search
