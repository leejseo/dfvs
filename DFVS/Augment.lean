import DFVS.Path
import Mathlib.Data.Fintype.Prod

/-! A residual traversal. Each newly marked node puts its outgoing
orientations onto the worklist once. Each orientation is inspected once
at most. A new node inherits its predecessor's flow with one update. -/

namespace DFVS.Flow.Network
open Finset Relation
universe u
variable {N E : Type u} [Fintype E] [DecidableEq N] [DecidableEq E]
  {g : Network N E} {f : E → ℕ}
noncomputable section

namespace Explore

/-- True denotes the original orientation of a wire. -/
abbrev Dart (E : Type u) := Bool × E

def origin (g : Network N E) (d : Dart E) :=
  if d.1 then g.tail d.2 else g.head d.2

def target (g : Network N E) (d : Dart E) :=
  if d.1 then g.head d.2 else g.tail d.2

def enabled (g : Network N E) (f : E → ℕ) (d : Dart E) : Prop :=
  if d.1 then f d.2 < g.cap d.2 else 0 < f d.2

def change (f f' : E → ℕ) (d : Dart E) :=
  Function.update f' d.2 (if d.1 then f d.2 + 1 else f d.2 - 1)

omit [Fintype E] [DecidableEq N] [DecidableEq E] in
theorem arc_iff {x y : N} :
    g.Arc f x y ↔ ∃ d, origin g d = x ∧ target g d = y ∧ enabled g f d := by
  constructor
  · rintro ⟨e,h|h⟩
    · exact ⟨(true,e),h⟩
    · exact ⟨(false,e),h⟩
  · rintro ⟨⟨_|_,e⟩,h⟩
    · exact ⟨e,Or.inr h⟩
    · exact ⟨e,Or.inl h⟩

omit [Fintype E] in
private theorem move {s : N} {d : Dart E} {A : Finset N} {f' : E → ℕ}
    (h : g.Path f s (origin g d) f' A) (fresh : target g d ∉ A) (can : enabled g f d) :
    g.Move f' (origin g d) (target g d) (change f f' d) := by
  rcases d with ⟨_|_,e⟩
  · have he : f' e = f e := h.fresh fresh (.inr rfl)
    change 0 < f e at can
    exact ⟨e,f e-1,rfl,Or.inr ⟨rfl,rfl,by omega,by omega⟩⟩
  · have he : f' e = f e := h.fresh fresh (.inl rfl)
    change f e < g.cap e at can
    exact ⟨e,f e+1,rfl,Or.inl ⟨rfl,rfl,by omega,by omega⟩⟩

structure State (N E : Type u) where
  seen : Finset N
  todo : Finset (Dart E)
  flow : N → E → ℕ

/-- Incidence list with one entry for each outgoing orientation. -/
def outgoing (g : Network N E) (x : N) := univ.filter fun d => origin g d = x

def start (g : Network N E) (f : E → ℕ) : State N E :=
  ⟨{g.src}, outgoing g g.src, fun _ => f⟩

instance (g : Network N E) (f : E → ℕ) (d : Dart E) : Decidable (enabled g f d) := by
  unfold enabled
  split <;> infer_instance

def inspect (g : Network N E) (f : E → ℕ) (x : State N E) (d : Dart E) : State N E :=
  if enabled g f d ∧ target g d ∉ x.seen then
    ⟨insert (target g d) x.seen, x.todo.erase d ∪ outgoing g (target g d),
     Function.update x.flow (target g d) (change f (x.flow (origin g d)) d)⟩
  else ⟨x.seen, x.todo.erase d, x.flow⟩

structure Good (g : Network N E) (f : E → ℕ) (x : State N E) : Prop where
  source : g.src ∈ x.seen
  can : ∀ v ∈ x.seen, g.Can f g.src v
  path : ∀ v ∈ x.seen, ∃ A ⊆ x.seen, g.Path f g.src v (x.flow v) A
  origin_seen : ∀ d ∈ x.todo, origin g d ∈ x.seen
  pending : ∀ d, origin g d ∈ x.seen → enabled g f d → target g d ∉ x.seen → d ∈ x.todo

theorem start_good (g : Network N E) (f : E → ℕ) : Good g f (start g f) := by
  refine ⟨mem_singleton_self _,?_,?_,?_,?_⟩
  · intro v hv
    rw [mem_singleton.mp hv]
  · intro v hv
    rw [mem_singleton.mp hv]
    exact ⟨_,Subset.refl _,.start⟩
  · intro d hd
    exact mem_singleton.mpr (mem_filter.mp hd).2
  · intro d hd _ _
    exact mem_filter.mpr ⟨mem_univ _,mem_singleton.mp hd⟩

variable {x : State N E} {d : Dart E}

theorem Good.step (hx : Good g f x) (hd : d ∈ x.todo) : Good g f (inspect g f x d) := by
  have ho := hx.origin_seen d hd
  unfold inspect
  split
  · rename_i h
    refine ⟨mem_insert_of_mem hx.source,?_,?_,?_,?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact (hx.can _ ho).tail (arc_iff.mpr ⟨d,rfl,rfl,h.1⟩)
      · exact hx.can v hv
    · intro v hv
      simp only
      rcases mem_insert.mp hv with rfl|hv
      · obtain ⟨A,hA,hp⟩ := hx.path _ ho
        have ht : target g d ∉ A := fun ht => h.2 (hA ht)
        rw [Function.update_self]
        exact ⟨_,insert_subset_insert _ hA,.extend hp ht (move hp ht h.1)⟩
      · have he : v ≠ target g d := fun he => h.2 (he ▸ hv)
        rw [Function.update_of_ne he]
        obtain ⟨A,hA,hp⟩ := hx.path v hv
        exact ⟨A,hA.trans (subset_insert _ _),hp⟩
    · intro b hb
      rcases mem_union.mp hb with hb|hb
      · exact mem_insert_of_mem (hx.origin_seen b (mem_erase.mp hb).2)
      · exact mem_insert.mpr (.inl (mem_filter.mp hb).2)
    · intro b hb hu hn
      rcases mem_insert.mp hb with hb|hb
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hb⟩)
      · have hne : b ≠ d := by
          rintro rfl
          exact hn (mem_insert_self ..)
        exact mem_union_left _ (mem_erase.mpr ⟨hne,hx.pending b hb hu (fun h' =>
          hn (mem_insert_of_mem h'))⟩)
  · rename_i h
    refine ⟨hx.source,hx.can,hx.path,fun b hb => hx.origin_seen b (mem_erase.mp hb).2,?_⟩
    intro b hb hu hn
    exact mem_erase.mpr ⟨by rintro rfl; exact h ⟨hu,hn⟩,hx.pending b hb hu hn⟩

/-- The potential includes both worklist entries and outgoing orientations
at vertices still to be discovered. -/
def available (g : Network N E) (x : State N E) : Finset (Dart E) :=
  univ.filter fun d => origin g d ∉ x.seen ∨ d ∈ x.todo

@[simp] theorem mem_available :
    d ∈ available g x ↔ origin g d ∉ x.seen ∨ d ∈ x.todo := by simp [available]

theorem Good.decrease (hx : Good g f x) (hd : d ∈ x.todo) :
    (available g (inspect g f x d)).card < (available g x).card := by
  have ho := hx.origin_seen d hd
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro b hb
    rw [mem_available] at hb ⊢
    unfold inspect at hb
    split at hb
    · rename_i h
      rcases hb with hu|hu
      · exact Or.inl fun he => hu (mem_insert_of_mem he)
      rcases mem_union.mp hu with hr|hr
      · exact Or.inr (mem_erase.mp hr).2
      · rw [(mem_filter.mp hr).2]
        exact Or.inl h.2
    · exact hb.imp_right fun hr => (mem_erase.mp hr).2
  · intro h
    have he := (mem_available.mp (h (mem_available.mpr (Or.inr hd))))
    unfold inspect at he
    split at he
    · rename_i hf
      rcases he with he|he
      · exact he (mem_insert_of_mem ho)
      rcases mem_union.mp he with hm|hm
      · exact (mem_erase.mp hm).1 rfl
      · exact hf.2 ((mem_filter.mp hm).2 ▸ ho)
    · exact (mem_erase.mp (he.resolve_left (not_not.mpr ho))).1 rfl

/-- Take any first pending orientation in the fixed finite enumeration. -/
def first (L : Finset (Dart E)) (h : L.Nonempty) : ↥L :=
  let hl : L.toList ≠ [] := by
    intro he
    obtain ⟨b,hb⟩ := h
    have hm := mem_toList.mpr hb
    rw [he] at hm
    contradiction
  ⟨L.toList.head hl, mem_toList.mp (List.head_mem hl)⟩

def run (g : Network N E) (f : E → ℕ) : ℕ → State N E → State N E × ℕ
  | 0, x => (x,0)
  | m+1, x =>
    if h : x.todo.Nonempty then
      let y := inspect g f x (first x.todo h)
      let r := run g f m y
      (r.1,r.2+1)
    else (x,0)

theorem run_spec (m : ℕ) (hx : Good g f x) (hm : (available g x).card ≤ m) :
    Good g f (run g f m x).1 ∧ (run g f m x).1.todo = ∅ ∧
      (run g f m x).2 ≤ (available g x).card := by
  induction m generalizing x with
  | zero =>
    refine ⟨hx,?_,Nat.zero_le _⟩
    apply eq_empty_of_forall_notMem
    intro d hd
    have : 0 < (available g x).card := card_pos.mpr ⟨d,mem_available.mpr (.inr hd)⟩
    omega
  | succ m ih =>
    rw [run]
    split
    · rename_i h
      have hd := (first x.todo h).2
      have hlt := hx.decrease hd
      obtain ⟨hy,he,hc⟩ := ih (hx.step hd) (by omega)
      exact ⟨hy,he,Nat.lt_of_le_of_lt hc hlt⟩
    · rename_i h
      exact ⟨hx,not_nonempty_iff_eq_empty.mp h,Nat.zero_le _⟩

omit [Fintype E] in
theorem Good.mem_iff (hx : Good g f x) (empty : x.todo = ∅) (v : N) :
    v ∈ x.seen ↔ g.Can f g.src v := by
  refine ⟨hx.can v,fun h => ?_⟩
  induction h with
  | refl => exact hx.source
  | tail _ ha ih =>
    obtain ⟨d,rfl,rfl,hu⟩ := arc_iff.mp ha
    by_contra hn
    have hm := hx.pending d ih hu hn
    rw [empty] at hm
    exact notMem_empty _ hm

def traverse (g : Network N E) (f : E → ℕ) :=
  run g f (2 * Fintype.card E) (start g f)

theorem traverse_spec (g : Network N E) (f : E → ℕ) :
    Good g f (traverse g f).1 ∧
      (∀ v, v ∈ (traverse g f).1.seen ↔ g.Can f g.src v) ∧
      (traverse g f).2 ≤ 2 * Fintype.card E := by
  have h : (available g (start g f)).card ≤ 2 * Fintype.card E := by
    simpa [Dart, Fintype.card_prod] using card_le_univ (available g (start g f))
  obtain ⟨hx,he,hc⟩ := run_spec _ (start_good g f) h
  exact ⟨hx,hx.mem_iff he,hc.trans h⟩

end Explore

/-- A successful residual traversal returns the updated flow. Each newly marked
node and each inspected wire orientation contributes one visit. -/
def augment (g : Network N E) (f : E → ℕ) : Option (E → ℕ) × ℕ :=
  let r := Explore.traverse g f
  (if g.dst ∈ r.1.seen then some (r.1.flow g.dst) else none, r.1.seen.card + r.2)

theorem augment_none :
    (g.augment f).1 = none ↔ ¬ g.Can f g.src g.dst := by
  simp [augment,(Explore.traverse_spec g f).2.1]

theorem augment_path {q : E → ℕ} (h : (g.augment f).1 = some q) :
    ∃ A, g.Path f g.src g.dst q A := by
  simp only [augment] at h
  split at h
  · rename_i hd
    obtain ⟨A,_,hp⟩ := (Explore.traverse_spec g f).1.path g.dst hd
    exact ⟨A, Option.some.inj h ▸ hp⟩
  · contradiction

theorem augment_visits [Fintype N] (g : Network N E) (f : E → ℕ) :
    (g.augment f).2 ≤ Fintype.card N + 2 * Fintype.card E :=
  Nat.add_le_add (card_le_univ _) (Explore.traverse_spec g f).2.2

namespace Explore

/-! ## Building and reusing incidence rows
The list fold prepends one orientation to the row of its origin.
The rows are duplicate-free, so viewing them as finite sets requires
no duplicate elimination. The counter records the number of insertions. -/

abbrev Rows (N E : Type u) := N → Finset (Dart E)

private def push (g : Network N E) (a : (N → List (Dart E)) × ℕ) (d : Dart E) :=
  let v := origin g d
  (Function.update a.1 v (d :: a.1 v), a.2+1)

omit [Fintype E] [DecidableEq E] in
private theorem push_row (g : Network N E) (L : List (Dart E))
    (a : (N → List (Dart E)) × ℕ) (v : N) :
    (L.foldl (push g) a).1 v =
      (L.filter fun d => origin g d == v).reverse ++ a.1 v := by
  induction L generalizing a with
  | nil => simp
  | cons d L ih =>
    rw [List.foldl_cons, ih]
    by_cases h : origin g d = v
    · simp [push,h]
    · simp [push,h,Function.update_of_ne (Ne.symm h)]

omit [Fintype E] [DecidableEq E] in
private theorem push_count (g : Network N E) (L : List (Dart E))
    (a : (N → List (Dart E)) × ℕ) :
    (L.foldl (push g) a).2 = a.2 + L.length := by
  induction L generalizing a with
  | nil => rfl
  | cons d L ih =>
    rw [List.foldl_cons, ih, List.length_cons]
    simp only [push]
    omega

private def collect (g : Network N E) :=
  (univ : Finset (Dart E)).toList.foldl (push g) (fun _ => [],0)

omit [DecidableEq E] in
private theorem row_nodup (g : Network N E) (v : N) : ((collect g).1 v).Nodup := by
  rw [collect,push_row,List.append_nil]
  exact List.nodup_reverse.mpr ((Finset.nodup_toList _).filter _)

/-- Construct the incidence table once, independently of the flow. -/
def rows (g : Network N E) : Rows N E × ℕ :=
  let r := collect g
  (fun v => ⟨r.1 v,row_nodup g v⟩,r.2)

omit [DecidableEq E] in
theorem rows_eq (g : Network N E) : (rows g).1 = outgoing g := by
  funext v
  ext d
  change d ∈ (collect g).1 v ↔ d ∈ outgoing g v
  simp [collect,push_row,outgoing]

omit [DecidableEq E] in
theorem rows_count (g : Network N E) : (rows g).2 = 2 * Fintype.card E := by
  simp [rows,collect,push_count,Dart,Fintype.card_prod]

private def inspectWith (g : Network N E) (tab : Rows N E) (f : E → ℕ)
    (x : State N E) (d : Dart E) : State N E :=
  if enabled g f d ∧ target g d ∉ x.seen then
    ⟨insert (target g d) x.seen, x.todo.erase d ∪ tab (target g d),
     Function.update x.flow (target g d) (change f (x.flow (origin g d)) d)⟩
  else ⟨x.seen, x.todo.erase d, x.flow⟩

private def runWith (g : Network N E) (tab : Rows N E) (f : E → ℕ) :
    ℕ → State N E → State N E × ℕ
  | 0, x => (x,0)
  | m+1, x =>
    if h : x.todo.Nonempty then
      let y := inspectWith g tab f x (first x.todo h)
      let r := runWith g tab f m y
      (r.1,r.2+1)
    else (x,0)

private theorem runWith_eq (g : Network N E) (f : E → ℕ) (m : ℕ) (x : State N E) :
    runWith g (outgoing g) f m x = run g f m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [runWith,run]
    split
    · simp only [ih]
      rfl
    · rfl

/-- The initial worklist and all newly discovered rows use the same table. -/
def traverseWith (g : Network N E) (tab : Rows N E) (f : E → ℕ) : State N E × ℕ :=
  runWith g tab f (2 * Fintype.card E) ⟨{g.src},tab g.src,fun _ => f⟩

theorem traverseWith_eq (g : Network N E) (f : E → ℕ)
    {tab : Rows N E} (h : tab = outgoing g) :
    traverseWith g tab f = traverse g f := by
  subst tab
  exact runWith_eq g f _ _

/-- Table construction preserves the full traversal state and inspection count. -/
theorem traverse_rows (g : Network N E) (f : E → ℕ) :
    traverseWith g (rows g).1 f = traverse g f :=
  traverseWith_eq g f (rows_eq g)

end Explore

end
end DFVS.Flow.Network
