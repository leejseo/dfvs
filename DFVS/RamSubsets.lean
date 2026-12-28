import DFVS.RamData

/-! # Traversing subsets without storing the family

Each internal node skips or takes one more element of a small list.
The two calls run consecutively and share a single accumulator.
The specification list only appears in proofs.
-/
namespace DFVS.Indexed
open Finset
variable {V A : Type} [DecidableEq V]

namespace Data
variable (d : Data V)

def enumSub (f : A → Mask V → Code A) : List V → Mask V → A → Code A
  | [], x, z => f z x
  | u :: us, x, z => do
    let w ← enumSub f us x z
    let y ← d.materialize (cup (single u) x)
    enumSub f us y w

def subsets (s : Mask V) (f : A → Mask V → Code A) (z : A) : Code A := do
  let L ← d.list s
  d.enumSub f L zero z

def order : List V → Mask V → List (Mask V)
  | [], x => [x]
  | u :: us, x => order us x ++ order us (cup (single u) x)

@[simp] theorem length_order (L : List V) (x : Mask V) : (order L x).length = 2^L.length := by
  induction L generalizing x with
  | nil => rfl
  | cons u us ih => simp [order,ih,pow_succ,Nat.mul_two]

theorem time_enumSub (f : A → Mask V → Code A) {c : ℕ}
    (hc : ∀ z x, (f z x).time ≤ c) (L : List V) (x : Mask V) (z : A) :
    (d.enumSub f L x z).time + (2*d.vs.length+3) ≤ 2^L.length * (c+ (2*d.vs.length+3)) := by
  induction L generalizing x z with
  | nil => simpa [enumSub] using hc z x
  | cons u us ih =>
    have h1 := ih x z
    have h2 := ih (d.materialize (cup (single u) x)).val (d.enumSub f us x z).val
    simp only [enumSub,Code.time_bind,time_materialize,List.length_cons,pow_succ,
      Nat.mul_two,add_mul]
    omega

theorem time_subsets (s : Mask V) (f : A → Mask V → Code A) (z : A) {c : ℕ}
    (hc : ∀ w x, (f w x).time ≤ c) :
    (d.subsets s f z).time ≤ 2^(d.card s).val * (c+ (2*d.vs.length+3)) := by
  have h := d.time_enumSub f hc (d.vs.filter s) zero z
  simp only [subsets,Code.time_bind,time_list,val_list,val_card]
  omega

variable {d}

theorem Valid.enumSub (h : d.Valid) (f : A → Mask V → Code A)
    (L : List V) (x : Mask V) (z : A) :
    (d.enumSub f L x z).val = (order L x).foldl (fun a b => (f a b).val) z := by
  induction L generalizing x z with
  | nil => rfl
  | cons u us ih => simp only [Data.enumSub,Code.val_bind,h.materialize,order,List.foldl_append,ih]

def seq (d : Data V) (s : Mask V) := order (d.vs.filter s) zero

theorem Valid.subsets (h : d.Valid) (s : Mask V) (f : A → Mask V → Code A) (z : A) :
    (d.subsets s f z).val = (d.seq s).foldl (fun a b => (f a b).val) z := by
  simp only [Data.subsets,Code.val_bind,val_list,h.enumSub,seq]

variable [Fintype V]

theorem read_inj : Function.Injective (read (V := V)) :=
  Function.LeftInverse.injective bits_read

private theorem mem_order (L : List V) (x b : Mask V) :
    b ∈ order L x ↔ read x ⊆ read b ∧ read b ⊆ L.toFinset ∪ read x := by
  induction L generalizing x with
  | nil =>
    simp only [order,List.mem_singleton,List.toFinset_nil,empty_union]
    exact ⟨fun e => by rw [e]; exact ⟨Subset.rfl,Subset.rfl⟩,
      fun h => read_inj (Subset.antisymm h.2 h.1)⟩
  | cons u us ih =>
    simp only [order,List.mem_append,ih,read_cup,read_single,List.toFinset_cons]
    constructor
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · exact ⟨h1,h2.trans (union_subset_union (subset_insert _ _) Subset.rfl)⟩
      · exact ⟨subset_union_right.trans h1,by simpa only [← insert_eq,insert_union,union_insert] using h2⟩
    · rintro ⟨h1,h2⟩
      by_cases hu : u ∈ read b
      · exact .inr ⟨union_subset (singleton_subset_iff.mpr hu) h1,by
          simpa only [← insert_eq,insert_union,union_insert] using h2⟩
      · refine .inl ⟨h1,?_⟩
        intro v hv
        rcases mem_union.mp (h2 hv) with h | h
        · rcases mem_insert.mp h with rfl | h
          · exact (hu hv).elim
          · exact mem_union_left _ h
        · exact mem_union_right _ h

theorem Valid.mem_seq (h : d.Valid) (s b : Mask V) :
    b ∈ d.seq s ↔ read b ⊆ read s := by
  have e := h.list s
  rw [val_list] at e
  simp [seq, mem_order, e]

theorem Valid.nodup_seq (h : d.Valid) (s : Mask V) :
    ((d.seq s).map read).Nodup := by
  have he : ((d.seq s).map read).toFinset = (read s).powerset := by
    ext B
    simp only [List.mem_toFinset,List.mem_map,h.mem_seq,mem_powerset]
    exact ⟨by rintro ⟨b,hb,rfl⟩; exact hb,fun hb => ⟨bits B,by simpa,read_bits B⟩⟩
  refine (Multiset.toFinset_card_eq_card_iff_nodup (m := Multiset.ofList ((d.seq s).map read))).mp ?_
  change ((d.seq s).map read).toFinset.card = ((d.seq s).map read).length
  rw [he,card_powerset,List.length_map,seq,length_order,← val_card,h.card]


/-- The countdown is one-based. Once it is zero the selected mask is
retained. Starting the next branch never changes a saved mask. -/
def chooseStep (z : ℕ × Mask V) (x : Mask V) :=
  (z.1-1, if z.1 = 1 then x else z.2)

def select (d : Data V) (s : Mask V) (test : Mask V → Code Bool) (j : ℕ) : Code (Mask V) := do
  let r ← d.subsets s (fun z x => do
    let ok ← test x
    return if ok then chooseStep z x else z) (j+1,zero)
  return r.2

omit [Fintype V] [DecidableEq V] in
private theorem select_stable (L : List (Mask V)) (x : Mask V) :
    L.foldl chooseStep (0,x) = (0,x) := by
  induction L with
  | nil => rfl
  | cons _ _ ih => exact ih

omit [Fintype V] [DecidableEq V] in
private theorem select_at {L : List (Mask V)} {x : Mask V} (hx : x ∈ L) :
    ∃ j < L.length, (L.foldl chooseStep (j+1,zero)).2 = x := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨0,by simp,congrArg Prod.snd (select_stable L _)⟩
    obtain ⟨j,hj,he⟩ := ih hx
    refine ⟨j+1,Nat.succ_lt_succ hj,?_⟩
    simpa [chooseStep] using he

omit [Fintype V] [DecidableEq V] in
private theorem filter_fold (L : List (Mask V)) (f : Mask V → Bool) (z : ℕ × Mask V) :
    L.foldl (fun a b => if f b then chooseStep a b else a) z =
      (L.filter f).foldl chooseStep z := by
  induction L generalizing z with
  | nil => rfl
  | cons x L ih => cases hf : f x <;> simp [hf,ih]

def selected (d : Data V) (s : Mask V) (test : Mask V → Code Bool) :=
  (d.seq s).filter fun x => (test x).val

def family (d : Data V) (s : Mask V) (test : Mask V → Code Bool) :=
  ((d.selected s test).map read).toFinset

theorem Valid.mem_family (h : d.Valid) (s : Mask V) (test : Mask V → Code Bool)
    (x : Mask V) : read x ∈ d.family s test ↔ read x ⊆ read s ∧ (test x).val = true := by
  simp only [family,selected,List.mem_toFinset,List.mem_map,List.mem_filter,h.mem_seq,
    read_inj.eq_iff,exists_eq_right]

theorem Valid.select_exists (h : d.Valid) {s : Mask V} {test : Mask V → Code Bool}
    {X : Finset V} {m : ℕ} (hx : X ∈ d.family s test) (hc : (d.family s test).card ≤ m) :
    ∃ j : Fin m, read (d.select s test j.val).val = X := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  have hn : ((d.selected s test).map read).Nodup :=
    (h.nodup_seq s).sublist (List.filter_sublist.map _)
  rw [family,List.toFinset_card_of_nodup hn,List.length_map] at hc
  obtain ⟨j,hj,he⟩ := select_at hb
  refine ⟨⟨j,hj.trans_le hc⟩,?_⟩
  simp only [select,Code.val_bind,h.subsets,Code.val_pure,filter_fold]
  exact congrArg read he

omit [Fintype V] in
theorem time_select (d : Data V) (s : Mask V) (test : Mask V → Code Bool) (j c : ℕ)
    (hc : ∀ x, (test x).time ≤ c) :
    (d.select s test j).time ≤ 2^(d.card s).val * (c+2+(2*d.vs.length+3)) + 2 := by
  simp only [select,Code.time_bind,Code.time_pure]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (d.time_subsets _ _ _ fun z x => by simp; have := hc x; omega) _) _

end Data
end DFVS.Indexed
