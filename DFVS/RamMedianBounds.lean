import DFVS.RamMedian

/-! # Bounds for the histogram, crossing test and array addresses -/
namespace DFVS.RamMedian
open Indexed Recursive Function Cut.Net

theorem outside_bin (xs : List ℕ) {j n : ℕ} (hj : n < j) :
    xs.foldr (add n) (fun _ => 0) j = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldr_cons,add]
    split
    next hi => rw [update_of_ne (by omega),ih]
    exact ih

variable {V : Type} {d : Data V} {n i : ℕ} {a : V → ℕ}

/-- A partial backward fold has processed a suffix of the vertex
events followed by the arc events, or just a suffix of the arc events. -/
theorem partial_bin {L : List ℕ} (h : L <:+ events d a) (n j : ℕ) :
    L.foldr (add n) (fun _ => 0) j ≤ L.length ∧ L.length < d.vol := by
  constructor
  · by_cases hj : j ≤ n
    · rw [bin_count L hj]
      exact List.countP_le_length
    rw [outside_bin L (by omega)]
    exact Nat.zero_le _
  · apply lt_of_le_of_lt h.length_le
    simp [events,Data.vol]

theorem prefix_bounds (d : Data V) (n : ℕ) (a : V → ℕ) (hi : i ≤ n+1) :
    let b := (fill d n a).val
    let s := (advance b (d.vs.length+d.es.length))^[i] (0,none,0)
    s.1 = i ∧ (∀ j, s.2.1 = some j → j < i) ∧ s.2.2 < d.vol ∧
    (i ≤ n → s.2.2 + b i < d.vol ∧ 2*(s.2.2 + b i) ≤ 2*d.vol) := by
  rw [fill_eq]
  let xs := events d a
  let total := d.vs.length + d.es.length
  let b := xs.foldr (add n) (fun _ => 0)
  have ht : xs.length < d.vol := by simp [xs,events,Data.vol]
  have hsum (j : ℕ) (hj : j ≤ n+1) :
      ((advance b total)^[j] (0,none,0)).2.2 < d.vol := by
    cases j with
    | zero => exact Nat.succ_pos _
    | succ j => exact lt_of_le_of_lt (counter_bounds xs n total j (by omega)).2 ht
  have hscan : (advance b total)^[i] (0,none,0) =
      (i,scan (histogram (n+1) xs) total i) := scan_eq _ _ _ _ hi
  refine ⟨congrArg Prod.fst hscan,?_,hsum i hi,?_⟩
  · intro j hj
    change ((advance b total)^[i] (0,none,0)).2.1 = some j at hj
    rw [hscan] at hj
    exact ((scan_spec _ _ _).2.2 j hj).1
  · intro h
    have ht := hsum (i+1) (Nat.succ_le_succ h)
    rw [iterate_succ_apply',hscan] at ht
    change (scan _ _ _).2 + b i < d.vol at ht
    change ((advance b total)^[i] (0,none,0)).2.2 + b i < d.vol ∧
      2*(((advance b total)^[i] (0,none,0)).2.2 + b i) ≤ 2*d.vol
    rw [hscan]
    exact ⟨ht,Nat.mul_le_mul_left _ ht.le⟩

variable [Fintype V]

theorem event_bounds {E : Type} {g : Flow.Network (Node V) E} {f : E → ℕ}
    (o : g.Numbering f) (s t : Mask (Node V)) (d : Data V) :
    let n := Fintype.card (Node V)
    let a := entry n o.rank s t
    ∀ j ∈ events d a, j ≤ n+1 := by
  intro n a j hj
  rcases List.mem_append.mp hj with hv|he
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    exact entry_le o s t x
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
    exact Nat.max_le.mpr ⟨entry_le o s t _,entry_le o s t _⟩

end DFVS.RamMedian
