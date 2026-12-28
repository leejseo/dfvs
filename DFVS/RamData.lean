import DFVS.RamProgram
import DFVS.RamFlowBase
import DFVS.RamMain

/-!
# Indexed graph data and materialized bit tables

The input lists each vertex and each distinct arc once. Vertex names
remain stable under restriction. The subtype of an induced graph erases
to the same names, so the two children need no permutation tables.
-/
namespace DFVS.Indexed
open Finset Function Compression
variable {V : Type}

abbrev Mask (V : Type) := V → Bool

def read [Fintype V] (X : Mask V) := univ.filter fun x => X x

@[simp] theorem mem_read [Fintype V] (X : Mask V) (v : V) : v ∈ read X ↔ X v = true := by
  simp [read]

def bits [DecidableEq V] (X : Finset V) : Mask V := fun x => decide (x ∈ X)

@[simp] theorem read_bits [Fintype V] [DecidableEq V] (X : Finset V) :
    read (bits X) = X := by ext; simp [bits]
@[simp] theorem bits_read [Fintype V] [DecidableEq V] (X : Mask V) :
    bits (read X) = X := by funext; simp [bits]

def zero : Mask V := fun _ => false
def one : Mask V := fun _ => true
def single [DecidableEq V] (v : V) : Mask V := fun u => decide (u = v)
def cup (x y : Mask V) : Mask V := fun u => x u || y u
def capM (x y : Mask V) : Mask V := fun u => x u && y u
def diff (x y : Mask V) : Mask V := fun u => x u && !y u

section
variable [Fintype V] [DecidableEq V] (X Y : Mask V)

omit [DecidableEq V] in
@[simp] theorem read_zero : read (zero : Mask V) = ∅ := by ext; simp [zero]
omit [DecidableEq V] in
@[simp] theorem read_one : read (one : Mask V) = univ := by ext; simp [one]
@[simp] theorem read_single (v : V) : read (single v) = {v} := by ext; simp [single]
@[simp] theorem read_cup : read (cup X Y) = read X ∪ read Y := by ext; simp [cup]
@[simp] theorem read_capM : read (capM X Y) = read X ∩ read Y := by ext; simp [capM]
@[simp] theorem read_diff : read (diff X Y) = read X \ read Y := by ext; simp [diff]

end

structure Data (V : Type) where
  vs : List V
  es : List (V × V)

namespace Data
variable (d : Data V) (x y : Mask V)

structure Valid : Prop where
  verts : RamFlow.Enum d.vs
  arcs : d.es.Nodup

def rel (u v : V) := (u,v) ∈ d.es
def vol := d.vs.length + d.es.length + 1

def tab [DecidableEq V] {A : Type} (default : A) (f : V → A) : Code (V → A) :=
  Code.back (fun u a => update a u (f u)) (fun _ => default) d.vs

def materialize [DecidableEq V] (f : Mask V) : Code (Mask V) := d.tab false f

def graph [Fintype V] : Recursive.Graph := ⟨V,inferInstance,d.rel⟩

private theorem set_all [DecidableEq V] {A : Type} (f a : V → A) (l : List V) (u : V)
    (hu : u ∈ l) : (l.foldr (fun v t => update t v (f v)) a) u = f u := by
  induction l with
  | nil => contradiction
  | cons v vs ih =>
    rw [List.foldr_cons]
    by_cases h : u = v
    · simp [h]
    rw [update_of_ne h]
    exact ih ((List.mem_cons.mp hu).resolve_left h)

theorem Valid.tab [DecidableEq V] {d : Data V} (h : d.Valid)
    {A : Type} (a : A) (f : V → A) : (d.tab a f).val = f := by
  rw [Data.tab,Code.val_back]
  exact funext fun u => set_all f _ _ u (h.verts.all u)

theorem Valid.materialize [DecidableEq V] {d : Data V} (h : d.Valid)
    (f : Mask V) : (d.materialize f).val = f := h.tab false f

@[simp] theorem time_tab [DecidableEq V] {A : Type} (a : A) (f : V → A) :
    (d.tab a f).time = 2*d.vs.length+1 := Code.time_back _ _ _

@[simp] theorem time_materialize [DecidableEq V] (f : Mask V) :
    (d.materialize f).time = 2*d.vs.length+1 := Code.time_back _ _ _

def card : Code ℕ := Code.back (fun u z => if x u then z+1 else z) 0 d.vs

def list : Code (List V) := Code.keep x d.vs

def subset : Code Bool := Code.back (fun u z => (!x u || y u) && z) true d.vs

def find : Code (Option V) := Code.back (fun u z => if x u then some u else z) none d.vs

def isolate : Code (Data V) := do
  let es ← Code.keep (fun e => !(x e.1 || x e.2)) d.es
  return ⟨d.vs, es⟩

def boundary [DecidableEq V] : Code (Mask V) := do
  let a ← d.materialize zero
  Code.scan (fun t e => if x e.1 && !x e.2 then update t e.2 true else t) d.es a

@[simp] theorem time_card : (d.card x).time = 2*d.vs.length+1 := Code.time_back _ _ _
@[simp] theorem time_list : (d.list x).time = 2*d.vs.length+1 := Code.time_keep _ _
@[simp] theorem time_subset : (d.subset x y).time = 2*d.vs.length+1 := Code.time_back _ _ _
@[simp] theorem time_find : (d.find x).time = 2*d.vs.length+1 := Code.time_back _ _ _
@[simp] theorem time_isolate : (d.isolate x).time = 2*d.es.length+3 := by simp [isolate]
@[simp] theorem time_boundary [DecidableEq V] :
    (d.boundary x).time = 2*d.vs.length+d.es.length+3 := by simp [boundary]; omega
@[simp] theorem val_list : (d.list x).val = d.vs.filter x := Code.val_keep _ _
@[simp] theorem val_isolate :
    (d.isolate x).val = ⟨d.vs, d.es.filter (fun e => !(x e.1 || x e.2))⟩ := by simp [isolate]

theorem val_card : (d.card x).val = (d.vs.filter x).length := by
  simp only [card,Code.val_back]
  induction d.vs with
  | nil => rfl
  | cons v vs ih => cases he : x v <;> simp [he,ih]

theorem isolate_vol : (d.isolate x).val.vol ≤ d.vol := by
  simp only [val_isolate,vol]
  have h := List.length_filter_le (fun e : V × V => !(x e.1 || x e.2)) d.es
  omega

theorem Valid.isolate {d : Data V} (h : d.Valid) (x : Mask V) :
    (d.isolate x).val.Valid := by
  rw [val_isolate]
  exact ⟨h.verts,h.arcs.filter _⟩

variable [Fintype V]

theorem isolate_rel : (d.isolate x).val.rel = remove d.rel (read x) := by
  funext u v
  apply propext
  simp only [rel, val_isolate, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.not_eq_true, remove,mem_read]
  tauto

omit [Fintype V] in
private theorem subset_fold (l : List V) :
    l.foldr (fun u z => (!x u || y u) && z) true = true ↔
      ∀ u ∈ l, x u = true → y u = true := by
  induction l with
  | nil => simp
  | cons v l ih => cases hv : x v <;> simp [ih,hv]

theorem Valid.subset {d : Data V} (h : d.Valid) (x y : Mask V) :
    (d.subset x y).val = true ↔ read x ⊆ read y := by
  rw [Data.subset,Code.val_back,subset_fold]
  simp [Finset.subset_iff,h.verts.all]

omit [Fintype V] in
private theorem first_hit (l : List V) :
    l.foldr (fun u z => if x u then some u else z) none = l.find? x := by
  induction l with
  | nil => rfl
  | cons v l ih => cases hv : x v <;> simp [hv,ih]

theorem Valid.find {d : Data V} (h : d.Valid) (x : Mask V) :
    ((d.find x).val = none → read x = ∅) ∧ (∀ v, (d.find x).val = some v → v ∈ read x) := by
  rw [Data.find, Code.val_back, first_hit]
  constructor
  · intro e
    apply eq_empty_of_forall_notMem
    intro v hv
    exact List.find?_eq_none.mp e v (h.verts.all v) ((mem_read x v).mp hv)
  · exact fun v e => (mem_read x v).mpr (List.find?_some e)

theorem Valid.list {d : Data V} [DecidableEq V] (h : d.Valid) (x : Mask V) :
    (d.list x).val.toFinset = read x := by
  ext v
  simp [h.verts.all]

theorem Valid.card {d : Data V} (h : d.Valid) (x : Mask V) :
    (d.card x).val = (read x).card := by
  classical
  rw [val_card,← List.toFinset_card_of_nodup (h.verts.nodup.filter x)]
  simpa only [val_list] using congrArg Finset.card (h.list x)

theorem Valid.count {d : Data V} (h : d.Valid) : d.es.length = arcCount d.rel := by
  classical
  rw [← List.toFinset_card_of_nodup h.arcs]
  unfold arcCount
  congr 1
  ext
  simp [rel]

theorem Valid.vol {d : Data V} (h : d.Valid) : d.vol = d.graph.size + 1 := by
  rw [Data.vol,h.count,h.verts.length]
  rfl


omit [Fintype V] in
private theorem bd_fold [DecidableEq V] (es : List (V × V)) (a : Mask V) (v : V) :
    es.foldl (fun t e => if x e.1 && !x e.2 then update t e.2 true else t) a v = true ↔
      a v = true ∨ x v = false ∧ ∃ u, x u = true ∧ (u,v) ∈ es := by
  induction es generalizing a with
  | nil => simp
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    rw [List.foldl_cons,ih]
    simp only [List.mem_cons, Prod.mk.injEq, and_or_left, exists_or]
    by_cases h : v = j
    · subst j
      cases hi : x i <;> cases hv : x v <;> simp [hi]
    · simp [h, apply_ite (fun t : V → Bool => t v)]

theorem Valid.boundary {d : Data V} [DecidableEq V] (h : d.Valid) (x : Mask V) :
    read (d.boundary x).val = Cut.boundary d.rel (read x) := by
  ext v
  simp only [Data.boundary, Code.val_bind, Code.val_scan, h.materialize, mem_read,
    bd_fold, Cut.mem_boundary, rel,zero]
  simp

end Data
end DFVS.Indexed
