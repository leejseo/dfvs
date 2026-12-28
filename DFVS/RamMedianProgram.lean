import DFVS.RamData

/-!
# Histogram selection from residual reachability and SCC labels

The caller supplies three indexed banks. For n network nodes we use
bins 0 through n. The value n+1 means a vertex never enters and its
events are skipped. Two linked scans fill the same histogram without
constructing an intermediate event list. The result consists of two
fully materialized vertex masks, including at the virtual endpoints.
-/

namespace DFVS.RamMedian
open Indexed Cut.Net Function
variable {V : Type}

def entry (n : ℕ) (rank : Node V → ℕ) (fromSrc toDst : Mask (Node V)) (x : V) : ℕ :=
  if fromSrc (orig x) then 0 else
  if toDst (orig x) then n+1 else rank (orig x) + 1

abbrev Bins := ℕ → ℕ

def clear (s : ℕ × Bins) : ℕ × Bins := (s.1+1,update s.2 s.1 0)

def add (n i : ℕ) (b : Bins) :=
  if i ≤ n then update b i (b i + 1) else b

def arcTime (a : V → ℕ) (e : V × V) := max (a e.1) (a e.2)

def fill (d : Data V) (n : ℕ) (a : V → ℕ) : Code Bins := do
  let z ← Code.clock clear (n+1) (0,fun _ => 0)
  let b ← Code.back (fun e => add n (arcTime a e)) z.2 d.es
  Code.back (fun v => add n (a v)) b d.vs

abbrev Prefix := ℕ × Option ℕ × ℕ

/-- Current bin, first crossing and running mass. -/
def advance (b : Bins) (total : ℕ) (s : Prefix) : Prefix :=
  let next := s.2.2 + b s.1
  (s.1+1,s.2.1.or (if total < 2*next then some s.1 else none),next)

def side (a : V → ℕ) (i : ℕ) : Mask V := fun x => decide (a x ≤ i)

def pair (n : ℕ) (a : V → ℕ) : Option ℕ → Mask V × Mask V
  | none => (side a n,one)
  | some 0 => (zero,side a 0)
  | some (i+1) => (side a i,side a (i+1))

variable [DecidableEq V]

def program (d : Data V) (rank : Node V → ℕ) (fromSrc toDst : Mask (Node V)) :
    Code (Mask V × Mask V) := do
  let nv ← Code.size d.vs
  let ne ← Code.size d.es
  let n := 2*nv + 2
  let a := entry n rank fromSrc toDst
  let b ← fill d n a
  let result ← Code.clock (advance b (nv+ne)) (n+1) (0,none,0)
  let p := pair n a result.2.1
  let lo ← d.materialize p.1
  let hi ← d.materialize p.2
  return (lo,hi)

theorem time_eq (d : Data V) (rank : Node V → ℕ) (fromSrc toDst : Mask (Node V)) :
    (program d rank fromSrc toDst).time = 12*d.vs.length + 4*d.es.length + 23 := by
  simp only [program,fill,Code.time_bind,Code.time_pure,Code.time_size,Code.val_size,
    Code.time_clock,Code.time_back,Data.time_materialize]
  omega

theorem time_program (d : Data V) (rank : Node V → ℕ) (fromSrc toDst : Mask (Node V)) :
    (program d rank fromSrc toDst).time ≤ 23*d.vol := by
  rw [time_eq,Data.vol]
  omega

omit [DecidableEq V] in
theorem clear_eq (i : ℕ) : clear^[i] (0,fun _ => 0) = (i,fun _ => 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply',ih]
    exact Prod.ext rfl (update_eq_self i (fun _ : ℕ => (0 : ℕ)))

/-- Proof-only list in the order of the two folds. -/
def events (d : Data V) (a : V → ℕ) := d.vs.map a ++ d.es.map (arcTime a)

omit [DecidableEq V] in
theorem fill_eq (d : Data V) (n : ℕ) (a : V → ℕ) :
    (fill d n a).val = (events d a).foldr (add n) (fun _ => 0) := by
  simp only [fill,Code.val_bind,Code.val_clock,Code.val_back,clear_eq,
    events,List.foldr_append,List.foldr_map]

open Recursive

theorem bin_count (xs : List ℕ) {j n : ℕ} (hj : j ≤ n) :
    xs.foldr (add n) (fun _ => 0) j = xs.countP (fun i => decide (i = j)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases he : i = j
    · subst i
      simp [add,hj,ih]
    by_cases hi : i ≤ n <;> simp [add,hi,he,Ne.symm he,ih]

theorem scan_eq (xs : List ℕ) (n total i : ℕ) (hi : i ≤ n+1) :
    (advance (xs.foldr (add n) (fun _ => 0)) total)^[i] (0,none,0) =
      (i,scan (histogram (n+1) xs) total i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hl : i ≤ n := by omega
    rw [iterate_succ_apply',ih (by omega)]
    simp only [advance,bin_count xs hl,scan,histogram_spec (Nat.lt_succ_of_le hl),Option.getD_some]


/-- A bin needs at most one word holding the number of events.
The scan counter after any prefix satisfies the same bound. -/
theorem counter_bounds (xs : List ℕ) (n total i : ℕ) (hi : i ≤ n) :
    xs.foldr (add n) (fun _ => 0) i ≤ xs.length ∧
    ((advance (xs.foldr (add n) (fun _ => 0)) total)^[i+1] (0,none,0)).2.2 ≤ xs.length := by
  rw [bin_count xs hi,scan_eq _ _ _ _ (Nat.succ_le_succ hi)]
  refine ⟨List.countP_le_length,?_⟩
  change (scan _ _ _).2 ≤ _
  rw [(scan_spec _ _ _).1,cumulative_spec xs (Nat.lt_succ_of_le hi)]
  exact List.countP_le_length

open Finset
variable [Fintype V] {d : Data V}

theorem events_count (hd : d.Valid) (a : V → ℕ) (i : ℕ) (S : Finset V)
    (hs : ∀ x, a x ≤ i ↔ x ∈ S) :
    (events d a).countP (fun j => decide (j ≤ i)) = mass d.graph S := by
  classical
  rw [events,List.countP_append,List.countP_map,List.countP_map,
      List.countP_eq_length_filter,List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hd.verts.nodup.filter _),
      ← List.toFinset_card_of_nodup (hd.arcs.filter _)]
  unfold mass Graph.size
  apply congrArg₂ Nat.add
  · have he : (d.vs.filter (fun x => decide (a x ≤ i))).toFinset = S := by
      ext x
      simp [hd.verts.all,hs]
    exact (congrArg Finset.card he).trans (Fintype.card_coe _).symm
  · symm
    unfold Compression.arcCount
    apply card_bij (fun e _ => (e.1.val,e.2.val))
    · intro e he
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨(mem_filter.mp he).2,decide_eq_true (Nat.max_le.mpr
          ⟨(hs _).mpr e.1.property,(hs _).mpr e.2.property⟩)⟩)
    · intro e _ f _ he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
    · intro e he
      obtain ⟨hm,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
      have hl : max (a e.1) (a e.2) ≤ i := of_decide_eq_true hb
      obtain ⟨h₁,h₂⟩ := Nat.max_le.mp hl
      exact ⟨(⟨e.1,(hs _).mp h₁⟩,⟨e.2,(hs _).mp h₂⟩),
        mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩

theorem total_mass (hd : d.Valid) : d.vs.length + d.es.length = mass d.graph univ := by
  have he := events_count hd (fun _ => 0) 0 univ (by simp)
  rw [events,List.countP_append,List.countP_map,List.countP_map,
    List.countP_eq_length_filter,List.countP_eq_length_filter] at he
  simp [Function.comp_def,arcTime] at he
  exact he

theorem program_value (hd : d.Valid) (r : Node V → ℕ) (s t : Mask (Node V)) :
    let n := Fintype.card (Node V)
    let a := entry n r s t
    let b := histogram (n+1) (events d a)
    (program d r s t).val = pair n a (scan b (mass d.graph univ) (n+1)).1 := by
  let n := 2*d.vs.length + 2
  let a := entry n r s t
  have he : Fintype.card (Node V) = n := by rw [node_count,← hd.verts.length]
  simp only [he,program,Code.val_bind,Code.val_pure,Code.val_size,
    Code.val_clock,hd.materialize,fill_eq]
  rw [scan_eq _ _ _ _ le_rfl,total_mass hd]

end DFVS.RamMedian
