import DFVS.RamGraphSearch
import DFVS.RamNet
import DFVS.RamSubsets

/-!
# Following one path of the separator tree

Read the path from the low bit upwards. At a leaf the machine ignores
the remaining bits. Only the current pair of inclusion and exclusion
masks is needed. Changing the pivot order can change the tree, so we
prove coverage for the order of vertices in the given input.
-/
namespace DFVS.Indexed.Data
open Finset Cut
variable {V : Type} [DecidableEq V] [Fintype V]
variable (d : Data V) (W S T U : Mask V) (p : ℕ)

def path : ℕ → Mask V → Mask V → ℕ → Code (Option (Mask V))
  | 0, i, b, _ => d.query W S T U p i b
  | m+1, i, b, j => do
    let z ← d.query W S T U p i b
    match z with
    | none => return none
    | some a =>
      let k ← d.boundary a
      let pivot ← d.find (diff k b)
      match pivot with
      | none => return some a
      | some u =>
        if j%2 = 0 then
          let t ← d.materialize (cup (single u) a)
          path m t b (j/2)
        else
          let t ← d.materialize (cup (single u) b)
          path m a t (j/2)

def pivotOf (d : Data V) (Y : Finset V) := (d.find (bits Y)).val

noncomputable def tree (m : ℕ) (i b : Mask V) :=
  (Cut.search (farQuery d.rel (read W) (read S) (read T) (read U) p)
    (Cut.boundary d.rel) d.pivotOf m (read i) (read b)).family

def side (j : ℕ) := d.path W S T U p (2*p) zero zero j

noncomputable def leaves := d.tree W S T U p (2*p) zero zero

variable {d}

theorem Valid.pivotOf (h : d.Valid) (Y : Finset V) :
    (d.pivotOf Y = none → Y = ∅) ∧ (∀ v, d.pivotOf Y = some v → v ∈ Y) := by
  simpa only [Data.pivotOf,read_bits] using h.find (bits Y)

private theorem pick_eq (h : d.Valid) (a b : Mask V) :
    d.pivotOf (Cut.boundary d.rel (read a) \ read b) =
      (d.find (diff (d.boundary a).val b)).val := by
  rw [← h.boundary,← read_diff,pivotOf,bits_read]

theorem Valid.path_time (h : d.Valid) (m : ℕ) (i b : Mask V) (j : ℕ) :
    (d.path W S T U p m i b j).time ≤ (m+1)*(544*(p+1)*d.vol) := by
  induction m generalizing i b j with
  | zero =>
    rw [path,zero_add,one_mul]
    exact (h.query_time W S T U p i b).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  | succ m ih =>
    have ht := h.query_time W S T U p i b
    have hv : d.vol ≤ (p+1) * d.vol := Nat.le_mul_of_pos_left _ (by omega)
    have hn : d.vs.length + d.es.length + 1 = d.vol := rfl
    rw [path,Code.time_bind,Nat.succ_mul (m+1)]
    rw [mul_assoc] at ht
    rw [mul_assoc 544]
    cases hz : (d.query W S T U p i b).val with
    | none => simp only [Code.time_pure]; omega
    | some a =>
      simp only [Code.time_bind,time_boundary,time_find]
      cases he : (d.find (diff (d.boundary a).val b)).val with
      | none => simp only [Code.time_pure]; omega
      | some v =>
        dsimp only
        split
        · have hb := ih (d.materialize (cup (single v) a)).val b (j/2)
          rw [mul_assoc 544] at hb
          simp only [Code.time_bind,time_materialize]
          omega
        · have hb := ih a (d.materialize (cup (single v) b)).val (j/2)
          rw [mul_assoc 544] at hb
          simp only [Code.time_bind,time_materialize]
          omega

theorem Valid.tree_iff (h : d.Valid) (m : ℕ) (i b : Mask V) (Y : Finset V) :
    Y ∈ d.tree W S T U p m i b ↔
      ∃ j < 2^m, (d.path W S T U p m i b j).val.map read = some Y := by
  induction m generalizing i b with
  | zero =>
    simp only [tree,search,path,h.query_val,pow_zero]
    cases farQuery d.rel (read W) (read S) (read T) (read U) p (read i) (read b) <;>
      simp [eq_comm]
  | succ m ih =>
    have e := h.query_val W S T U p i b
    simp only [tree,search,← e,path,Code.val_bind]
    cases hz : (d.query W S T U p i b).val with
    | none => simp
    | some a =>
      simp only [Option.map_some,pick_eq h]
      cases hv : (d.find (diff (d.boundary a).val b)).val with
      | none => simp [eq_comm,hv]; exact fun _ => ⟨0, Nat.two_pow_pos _⟩
      | some u =>
        have l := ih (cup (single u) a) b
        have r := ih a (cup (single u) b)
        simp only [tree,read_cup,read_single,← insert_eq] at l r
        simp only [mem_union,l,r,pow_succ]
        constructor
        · rintro (⟨j,hj,he⟩|⟨j,hj,he⟩)
          · refine ⟨2*j,by omega,?_⟩
            simpa only [hv,show 2*j%2 = 0 by omega,if_true,Code.val_bind,h.materialize,
              show 2*j/2 = j by omega] using he
          · refine ⟨2*j+1,by omega,?_⟩
            simpa only [hv,show (2*j+1)%2 ≠ 0 by omega,if_false,Code.val_bind,h.materialize,
              show (2*j+1)/2 = j by omega] using he
        · rintro ⟨j,hj,he⟩
          by_cases hj' : j%2 = 0
          · exact .inl ⟨j/2,by omega,by simpa only [hv,if_pos hj',Code.val_bind,h.materialize] using he⟩
          · exact .inr ⟨j/2,by omega,by simpa only [hv,if_neg hj',Code.val_bind,h.materialize] using he⟩


theorem Valid.side_iff (h : d.Valid) (Y : Finset V) :
    Y ∈ d.leaves W S T U p ↔
      ∃ j < 4^p, (d.side W S T U p j).val.map read = some Y := by
  rw [leaves,h.tree_iff,pow_mul]
  rfl

theorem leaves_card (d : Data V) : (d.leaves W S T U p).card ≤ 4^p := by
  have h := (search_bounds (farQuery d.rel (read W) (read S) (read T) (read U) p)
    (Cut.boundary d.rel) d.pivotOf (2*p) (read zero) (read zero)).1
  rw [pow_mul] at h
  exact h

theorem Valid.cover (h : d.Valid) :
    Cover d.rel (read S) (read T) p (Legal d.rel (read W) (read S) (read U))
      (d.leaves W S T U p) := by
  have eq : Req d.rel (read W) (read S) (read U) ∅ ∅ =
      Legal d.rel (read W) (read S) (read U) := by
    funext A
    simp [Req]
  simp only [leaves,tree,read_zero]
  rw [← eq]
  exact search_cover farQuery_spec h.pivotOf _ (fun _ _ => empty_subset _)
    (fun _ _ => by omega)

theorem Valid.side_time (h : d.Valid) (j : ℕ) :
    (d.side W S T U p j).time ≤ 2^(2*p+11)*d.vol := by
  refine (h.path_time W S T U p (2*p) zero zero j).trans ?_
  rw [← mul_assoc,← mul_assoc,pow_add, two_mul, pow_add]
  have ha : p+1 ≤ 2^p := Nat.lt_two_pow_self
  have hc := Nat.mul_le_mul (show 2*p+1 ≤ 2*2^p by omega) ha
  apply Nat.mul_le_mul_right
  rw [show (p+p+1)*544*(p+1) = (2*p+1)*(p+1)*544 by ring]
  rw [mul_assoc] at hc
  omega

end DFVS.Indexed.Data
