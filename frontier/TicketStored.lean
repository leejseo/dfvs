import TicketLocate

/-! # The address of a field in the original mixed-radix representation -/
namespace DFVS.Flat.TicketQuery
open Cslib.WordRAM Finset RamTicket TicketDigits
open Induce (Mem)
open TicketPatch (R)

variable {h b w j a : ℕ} {M : Mem} {X Y : List ℕ} {p : Profile h b} {u : p.Ticket}
  {y z : Data R}

structure Held (w j : ℕ) (M : Mem) (L : List ℕ) : Prop where
  row : Block.HoldsList j L M
  room : Fits w (j+L.length)

theorem Held.left (h : Held w j M (X ++ Y)) : Held w j M X :=
  ⟨(Block.holdsList_append_iff.mp h.row).1,h.room.of_le (by rw [List.length_append];omega)⟩

theorem Held.right (h : Held w j M (X ++ Y)) : Held w (j+X.length) M Y :=
  ⟨(Block.holdsList_append_iff.mp h.row).2,h.room.of_le (by rw [List.length_append];omega)⟩

theorem Held.word (h : Held w j M [a]) : M j = a := (Block.holdsList_cons_iff.mp h.row).1

theorem Held.addr (h : Held w j M X) : Fits w j := h.room.of_le (Nat.le_add_right _ _)

/-- The representation invariant between successive graph operations. -/
structure Resident (p : Profile h b) (u : p.Ticket) (w : ℕ) (y : Data R) : Prop
    extends Record p w y where
  row : Block.HoldsList (y.regs 67) ((TicketDigits.layout p).encode u) y.mem
  room : Fits w (y.regs 67 + ((TicketDigits.layout p).encode u).length)
  ptr : y.regs 166 ≤ y.regs 67

theorem resident {x : Outer h b} (lib : TicketPatch.Loaded w y x p u)
    (bits : wordBits h b ≤ w) (ptr : y.regs 166 ≤ y.regs 67) :
    Resident p u w y := ⟨of_loaded lib bits,lib.row,lib.room,ptr⟩

theorem Resident.frame (d : Resident p u w y)
    (mem : ∀ a, y.regs 166 ≤ a → z.mem a = y.mem a)
    (keep : ∀ i : Fin R, i.val < 167 → z.regs i = y.regs i) :
    Resident p u w z := by
  refine ⟨d.toRecord.keep mem keep,?_,?_,?_⟩
  · rw [keep 67 (by decide)]
    intro i
    change z.mem (y.regs 67+i.val) = _
    rw [mem _ (d.ptr.trans (Nat.le_add_right _ _))]
    exact d.row i
  · rw [keep 67 (by decide)]
    exact d.room
  · rw [keep 166 (by decide),keep 67 (by decide)]
    exact d.ptr

theorem Resident.held (d : Resident p u w y) : Held w (y.regs 67) y.mem ((TicketDigits.layout p).encode u) :=
  ⟨d.row,d.room⟩

section Table
variable {ι : Type} [LinearOrder ι] {T : ι → Type} {c : ∀ i, Index (T i)}
  {k : ℕ} {q : ∀ i, Layout k (c i)} {L : List ι} {f : ι → List ℕ}

private theorem cells_val (q : ∀ i, Layout k (c i)) (d : ∀ i, T i)
    (L : List ι) (hn : L.Nodup) :
    (Layout.cells q L hn).encode (fun i _ => d i) =
    L.flatMap (fun i => (q i).encode (d i)) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.flatMap_cons,← ih (List.nodup_cons.mp hn).2]
    rfl

theorem table_val [Fintype ι] (q : ∀ i, Layout k (c i)) (d : ∀ i, T i) :
    (Layout.table q).encode d =
    ((univ : Finset ι).sort (· ≤ ·)).flatMap (fun i => (q i).encode (d i)) :=
  cells_val _ _ _ (sort_nodup _ _)

theorem table_len [Fintype ι] (q : ∀ i, Layout k (c i)) (d : ∀ i, T i) :
    ((Layout.table q).encode d).length = ∑ i, ((q i).encode (d i)).length := by
  rw [table_val,List.length_flatMap,← List.sum_toFinset _ (sort_nodup _ _)]
  simp

private theorem read_row (hj : Held w j M (L.flatMap f)) (ho : L.Pairwise (· < ·))
    (i : ι) (hi : i ∈ L) :
    Held w (j+∑ r ∈ L.toFinset, if r < i then (f r).length else 0) M (f i) := by
  induction L generalizing j with
  | nil => contradiction
  | cons r L ih =>
    rw [List.flatMap_cons] at hj
    obtain ⟨le,o⟩ := List.pairwise_cons.mp ho
    have hn : r ∉ L := fun h => lt_irrefl _ (le _ h)
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hn)]
    rcases List.mem_cons.mp hi with e|h
    · subst i
      rw [if_neg (lt_irrefl _),Finset.sum_eq_zero (fun x hx =>
        if_neg (not_lt.mpr (le _ (List.mem_toFinset.mp hx)).le)),zero_add,add_zero]
      exact hj.left
    rw [if_pos (le _ h),← add_assoc]
    exact ih hj.right o h

theorem read_table [Fintype ι] (q : ∀ i, Layout k (c i)) (d : ∀ i, T i)
    (hj : Held w j M ((Layout.table q).encode d)) (i : ι) :
    Held w (j+∑ r, if r < i then ((q r).encode (d r)).length else 0) M ((q i).encode (d i)) := by
  rw [table_val] at hj
  have h := read_row hj (sortedLT_sort univ).pairwise i (by simp)
  simpa using h

theorem entries {n : ℕ} {T : Fin n → Type} {c : ∀ i, Index (T i)}
    (q : ∀ i, Layout k (c i)) (d : ∀ i, T i) (v : Fin n → ℕ)
    (eq : ∀ i, (q i).encode (d i) = [v i]) :
    (Layout.table q).encode d = List.ofFn v := by
  have he : (univ : Finset (Fin n)).sort (· ≤ ·) = List.finRange n := by
    rw [← List.toFinset_finRange n]
    exact (List.toFinset_sort _ (List.nodup_finRange n)).mpr
      ((List.sortedLT_finRange n).pairwise.imp fun h => le_of_lt h)
  rw [table_val,he,List.ofFn_eq_map,List.map_eq_flatMap]
  simp only [eq]
end Table

end DFVS.Flat.TicketQuery
