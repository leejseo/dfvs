import DFVS.RamRows

/-!
# A packed representation of adjacency rows

For n vertices and m arc occurrences we store two arrays of n words
and one array of m target words. A row starts at the sum of the lengths
of the preceding rows. Empty rows may have start address m, but every
actual read uses a strictly smaller address. The deletion mask is a
separate array, so it can change without repacking the graph.
-/

namespace DFVS.RamCycle
open Finset

variable {n m : ℕ}

/-- Offset of row v in the array of targets, in vertex order. -/
def rowBase (d : Fin n → ℕ) (v : Fin n) :=
  ∑ u ∈ univ.filter (fun u => u < v), d u

/-- The end of row v is bounded by the sum over any collection
containing every row up to and including v. -/
private theorem row_end_le (d : Fin n → ℕ) (v : Fin n) (T : Finset (Fin n))
    (hT : ∀ u, u ≤ v → u ∈ T) :
    rowBase d v + d v ≤ ∑ u ∈ T, d u := by
  unfold rowBase
  rw [add_comm, ← sum_insert (by simp)]
  apply sum_le_sum_of_subset
  intro u hu
  rcases mem_insert.mp hu with rfl | h
  · exact hT _ le_rfl
  · exact hT u (mem_filter.mp h).2.le

private theorem row_before (d : Fin n → ℕ) {u v : Fin n} (h : u < v) :
    rowBase d u + d u ≤ rowBase d v :=
  row_end_le d u _ (fun _ hx => mem_filter.mpr ⟨mem_univ _, hx.trans_lt h⟩)

/-- Each occurrence in a row gets one address, with no gaps or overlaps.
The map works also for repeated targets and zero-length rows. -/
def rowAddress (d : Fin n → ℕ) (total : ∑ u, d u = m)
    (i : Σ v, Fin (d v)) : Fin m :=
  ⟨rowBase d i.1 + i.2.val, (Nat.add_lt_add_left i.2.isLt _).trans_le
    ((row_end_le d i.1 univ (fun u _ => mem_univ u)).trans_eq total)⟩

theorem rowAddress_bijective (d : Fin n → ℕ) (total : ∑ u, d u = m) :
    Function.Bijective (rowAddress d total) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [Fintype.card_sigma,total]⟩
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  have e : rowBase d u + i.val = rowBase d v + j.val := congrArg Fin.val h
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have := row_before d hlt
    omega
  · have : i = j := Fin.ext (by omega)
    rw [this]
  · have := row_before d hgt
    omega

/-- The last two fields certify the layout and carry no runtime data.
Degrees and offsets fit in words ranging from zero through m. -/
structure Packed (n m : ℕ) where
  deg : Fin n → Fin (m+1)
  base : Fin n → Fin (m+1)
  dst : Fin m → Fin n
  total : (∑ u, (deg u).val) = m
  base_eq : ∀ v, (base v).val = rowBase (fun u => (deg u).val) v

namespace Packed

variable (a : Packed n m)

/-- A valid slot index cannot run off the end of the target array. -/
theorem address_lt (v : Fin n) (j : Fin (a.deg v).val) :
    (a.base v).val + j.val < m := by
  rw [a.base_eq]
  exact (rowAddress _ a.total ⟨v,j⟩).isLt

/-- Only the stored offset is used to form the address. -/
def address (v : Fin n) (j : Fin (a.deg v).val) : Fin m :=
  ⟨(a.base v).val + j.val, a.address_lt v j⟩

theorem address_bijective :
    Function.Bijective (fun i : Σ v, Fin (a.deg v).val => a.address i.1 i.2) := by
  have he : (fun i : Σ v, Fin (a.deg v).val => a.address i.1 i.2) =
      rowAddress (fun u => (a.deg u).val) a.total := by
    funext i
    apply Fin.ext
    simp only [address,rowAddress,a.base_eq]
  rw [he]
  exact rowAddress_bijective _ _

def read (v : Fin n) (j : Fin (a.deg v).val) : Fin n :=
  a.dst (a.address v j)

def rows (deleted : Fin n → Bool) : Input n :=
  ⟨fun v => (a.deg v).val, a.read, deleted⟩

@[simp] theorem rows_arcs (deleted : Fin n → Bool) : (a.rows deleted).arcs = m :=
  a.total

theorem rows_adj (deleted : Fin n → Bool) (v : Fin n) (j : Fin (a.deg v).val) :
    (a.rows deleted).adj v j = a.dst ⟨(a.base v).val + j.val, a.address_lt v j⟩ := rfl

end Packed

/-- Every indexed row input has a packed representation preserving the
exact row order and multiplicities. This is a representation theorem,
with no charge asserted for converting between input formats. -/
theorem packed_exists (g : Input n) : ∃ a : Packed n g.arcs, a.rows g.deleted = g := by
  let e := Equiv.ofBijective (rowAddress g.deg (m := g.arcs) rfl)
    (rowAddress_bijective _ _)
  let a : Packed n g.arcs := {
    deg := fun v => ⟨g.deg v, Nat.lt_succ_of_le (g.degree_le v)⟩
    base := fun v => ⟨rowBase g.deg v, Nat.lt_succ_of_le
      ((Nat.le_add_right _ _).trans (row_end_le g.deg v univ (fun u _ => mem_univ u)))⟩
    dst := fun t => g.adj (e.symm t).1 (e.symm t).2
    total := rfl
    base_eq := fun _ => rfl }
  have hr : a.read = g.adj := by
    funext v j
    change g.adj (e.symm (e ⟨v,j⟩)).1 (e.symm (e ⟨v,j⟩)).2 = _
    rw [e.symm_apply_apply]
  refine ⟨a,?_⟩
  unfold Packed.rows
  rw [hr]

end DFVS.RamCycle
