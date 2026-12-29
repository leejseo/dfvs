import DFVS.RamLoad

/-!
# Loading a graph with linear storage

The first pass prepends each target to its source bucket. The second pass
visits every source exactly once. A target mark is the last source for
which we emitted an arc to that target. No mark needs to be cleared
between rows. Both vectors are initialized by explicit pushes into space
reserved for n words. The input may contain loops and repeated arcs.
-/

namespace DFVS.Indexed.Buckets
open Finset
variable {n : ℕ} {A : Type}

abbrev Arc (n : ℕ) := Fin n × Fin n
abbrev Rows (n : ℕ) := Vector (List (Fin n)) n
abbrev Marks (n : ℕ) := Vector (Option (Fin n)) n
abbrev State (n : ℕ) := Marks n × List (Arc n)

/-- Reserve space once, then initialize one entry at each return. -/
def fill (cap : ℕ) (a : A) : (j : ℕ) → Code (Vector A j)
  | 0 => pure (Vector.emptyWithCapacity cap)
  | j+1 => do
    let xs ← fill cap a j
    return xs.push a

theorem fill_time (cap : ℕ) (a : A) (j : ℕ) : (fill cap a j).time = 2*j+1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [fill,Code.time_bind,Code.time_pure,ih]
    omega

private theorem fill_get (cap : ℕ) (a : A) (j : ℕ) (i : Fin j) :
    (fill cap a j).val.get i = a := by
  induction j with
  | zero => exact Fin.elim0 i
  | succ j ih =>
    simp only [fill,Code.val_bind,Code.val_pure]
    change ((fill cap a j).val.push a)[i.val] = a
    rw [Vector.getElem_push]
    split
    · exact ih ⟨i.val,by assumption⟩
    · rfl

private theorem get_set (xs : Vector A n) (i : Fin n) (a : A) (j : Fin n) :
    (xs.set i.val a).get j = if i = j then a else xs.get j := by
  change (xs.set i.val a)[j.val] = if i = j then a else xs[j.val]
  simp only [Vector.getElem_set,Fin.ext_iff]

/-- The bucket vector is threaded through the scan, with one update per arc. -/
def push (r : Rows n) (a : Arc n) : Rows n :=
  r.set a.1.val (a.2 :: r.get a.1)

def build (n : ℕ) (es : List (Arc n)) : Code (Rows n) := do
  let r ← fill n ([] : List (Fin n)) n
  Code.scan push es r

def cells (r : Rows n) := ∑ u : Fin n, (r.get u).length

theorem push_cells (r : Rows n) (a : Arc n) : cells (push r a) = cells r + 1 := by
  have he (u : Fin n) : ((push r a).get u).length =
      (r.get u).length + (if a.1 = u then 1 else 0) := by
    rw [push,get_set]
    split
    · subst u; simp
    · simp
  simp only [cells,he,sum_add_distrib]
  simp

theorem scan_cells (es : List (Arc n)) (r : Rows n) :
    cells (es.foldl push r) = cells r + es.length := by
  induction es generalizing r with
  | nil => rfl
  | cons a es ih =>
    rw [List.foldl_cons,ih,push_cells,List.length_cons]
    omega

theorem build_cells (n : ℕ) (es : List (Arc n)) : cells (build n es).val = es.length := by
  rw [build,Code.val_bind,Code.val_scan,scan_cells]
  simp [cells,fill_get]

theorem build_time (n : ℕ) (es : List (Arc n)) :
    (build n es).time = 2*n+es.length+3 := by
  rw [build,Code.time_bind,fill_time,Code.time_scan]
  omega

private theorem push_mem (r : Rows n) (a : Arc n) (u v : Fin n) :
    v ∈ (push r a).get u ↔ (u,v) = a ∨ v ∈ r.get u := by
  rcases a with ⟨x,y⟩
  rw [push,get_set]
  by_cases h : x = u
  · subst x; simp
  simp [h,Ne.symm h]

private theorem scan_mem (es : List (Arc n)) (r : Rows n) (u v : Fin n) :
    v ∈ (es.foldl push r).get u ↔ (u,v) ∈ es ∨ v ∈ r.get u := by
  induction es generalizing r with
  | nil => simp
  | cons a es ih =>
    rw [List.foldl_cons,ih,push_mem,List.mem_cons]
    tauto

theorem build_mem (es : List (Arc n)) (u v : Fin n) :
    v ∈ (build n es).val.get u ↔ (u,v) ∈ es := by
  rw [build,Code.val_bind,Code.val_scan,scan_mem,fill_get]
  simp

/-- The target index is sufficient because all occurrences of one source
are processed consecutively. -/
def emit (u : Fin n) (s : State n) (v : Fin n) : State n :=
  if s.1.get v = some u then s
  else (s.1.set v.val (some u), (u,v) :: s.2)

def visit (r : Rows n) : List (Fin n) → State n → Code (State n)
  | [], s => pure s
  | u::us, s => do
    let t ← Code.scan (emit u) (r.get u) s
    visit r us t

def load (n : ℕ) (es : List (Arc n)) : Code (Data (Fin n)) := do
  let vs ← Data.vertices n n le_rfl
  let r ← build n es
  let marks ← fill n (none : Option (Fin n)) n
  let z ← visit r vs (marks,[])
  return ⟨vs,z.2⟩

theorem visit_time (r : Rows n) (vs : List (Fin n)) (s : State n) :
    (visit r vs s).time = 2*vs.length+(vs.map (fun u => (r.get u).length)).sum+1 := by
  induction vs generalizing s with
  | nil => rfl
  | cons u us ih =>
    rw [visit,Code.time_bind,Code.time_scan,ih]
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem visit_vertices_time (r : Rows n) (s : State n) :
    (visit r (Data.vertices n n le_rfl).val s).time = 2*n+cells r+1 := by
  obtain ⟨hn,hm,hl,_⟩ := Data.vertices_spec n n le_rfl
  have he : (Data.vertices n n le_rfl).val.toFinset = univ := by
    ext v
    exact List.mem_toFinset.trans ((hm v).trans (iff_of_true v.isLt (mem_univ _)))
  rw [visit_time,hl,← List.sum_toFinset _ hn,he,cells]

theorem load_time_eq (n : ℕ) (es : List (Arc n)) :
    (load n es).time = 8*n+2*es.length+11 := by
  simp only [load,Code.time_bind,Code.time_pure,(Data.vertices_spec n n le_rfl).2.2.2,
    build_time,fill_time,visit_vertices_time,build_cells]
  omega

theorem load_time (n : ℕ) (es : List (Arc n)) :
    (load n es).time ≤ 16*(n+es.length+1) := by
  rw [load_time_eq]
  omega

/-- At the current source, equality with the mark is equivalent to a
previous occurrence of the ordered pair in the output. -/
private def Stamped (s : State n) (u : Fin n) : Prop :=
  ∀ v, s.1.get v = some u ↔ (u,v) ∈ s.2

/-- An unvisited source is absent from both the marks and the output. -/
private def Fresh (s : State n) (u : Fin n) : Prop :=
  ∀ v, s.1.get v ≠ some u ∧ (u,v) ∉ s.2

private theorem Fresh.stamped {s : State n} {u : Fin n} (h : Fresh s u) : Stamped s u :=
  fun v => iff_of_false (h v).1 (h v).2

private theorem emit_spec (u v : Fin n) (s : State n) (hn : s.2.Nodup)
    (h : Stamped s u) :
    let t := emit u s v
    t.2.Nodup ∧ Stamped t u ∧ (∀ x, x ≠ u → Fresh s x → Fresh t x) ∧
      (∀ x y, (x,y) ∈ t.2 ↔ (x,y) ∈ s.2 ∨ x = u ∧ y = v) ∧
      s.2.length ≤ t.2.length ∧ t.2.length ≤ s.2.length+1 := by
  unfold emit
  split
  · rename_i he
    refine ⟨hn,h,fun _ _ hx => hx,?_,le_rfl,Nat.le_succ _⟩
    intro x y
    exact ⟨Or.inl,fun hx => by
      rcases hx with hx|⟨rfl,rfl⟩
      · exact hx
      exact (h _).mp he⟩
  · rename_i he
    refine ⟨List.nodup_cons.mpr ⟨fun hv => he ((h _).mpr hv),hn⟩,?_,?_,?_,
      Nat.le_succ _,le_rfl⟩
    · intro y
      simp only [get_set,List.mem_cons,Prod.mk.injEq,true_and]
      by_cases e : v = y
      · subst y; simp
      simp [e,Ne.symm e,h y]
    · intro x hxu hx y
      simp only [get_set,List.mem_cons,Prod.mk.injEq,hxu,false_and,false_or]
      refine ⟨?_,(hx y).2⟩
      split
      · exact fun he' => hxu (Option.some.inj he'.symm)
      exact (hx y).1
    · intro x y
      simp [or_comm]

private theorem row_spec (u : Fin n) (L : List (Fin n)) (s : State n) (hn : s.2.Nodup)
    (h : Stamped s u) :
    let t := L.foldl (emit u) s
    t.2.Nodup ∧ (∀ x, x ≠ u → Fresh s x → Fresh t x) ∧
      (∀ x y, (x,y) ∈ t.2 ↔ (x,y) ∈ s.2 ∨ x = u ∧ y ∈ L) ∧
      s.2.length ≤ t.2.length ∧ t.2.length ≤ s.2.length+L.length := by
  induction L generalizing s with
  | nil => simp [hn]
  | cons v L ih =>
    obtain ⟨hn',h',hf,hm,hl,hu⟩ := emit_spec u v s hn h
    obtain ⟨hr,hrf,hrm,hrl,hru⟩ := ih _ hn' h'
    rw [List.foldl_cons]
    refine ⟨hr,fun x hx hfx => hrf x hx (hf x hx hfx),?_,hl.trans hrl,?_⟩
    · intro x y
      rw [hrm,hm,List.mem_cons]
      tauto
    · rw [List.length_cons]
      omega

private theorem visit_spec (r : Rows n) (vs : List (Fin n)) (s : State n)
    (hd : vs.Nodup) (hn : s.2.Nodup) (hf : ∀ u ∈ vs, Fresh s u) :
    let t := (visit r vs s).val
    t.2.Nodup ∧
      (∀ x y, (x,y) ∈ t.2 ↔ (x,y) ∈ s.2 ∨ x ∈ vs ∧ y ∈ r.get x) ∧
      s.2.length ≤ t.2.length ∧
      t.2.length ≤ s.2.length+(vs.map (fun u => (r.get u).length)).sum := by
  induction vs generalizing s with
  | nil => simp [visit,hn]
  | cons u us ih =>
    obtain ⟨hu,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨hn',hf',hm,hl,hh⟩ :=
      row_spec u (r.get u) s hn (hf u (List.mem_cons_self ..)).stamped
    have hnext (x : Fin n) (hx : x ∈ us) : Fresh ((r.get u).foldl (emit u) s) x :=
      hf' x (fun e => hu (e ▸ hx)) (hf x (List.mem_cons_of_mem _ hx))
    obtain ⟨hn'',hm',hl',hh'⟩ := ih _ hd hn' hnext
    simp only [visit,Code.val_bind,Code.val_scan]
    refine ⟨hn'',?_,hl.trans hl',?_⟩
    · intro x y
      rw [hm',hm,List.mem_cons]
      by_cases e : x = u
      · subst x; tauto
      tauto
    · rw [List.map_cons,List.sum_cons]
      omega

private theorem all_rows (r : Rows n) :
    let vs := (Data.vertices n n le_rfl).val
    let z := (visit r vs ((fill n (none : Option (Fin n)) n).val,[])).val
    z.2.Nodup ∧ (∀ x y, (x,y) ∈ z.2 ↔ y ∈ r.get x) ∧ z.2.length ≤ cells r := by
  obtain ⟨hn,hm,_,_⟩ := Data.vertices_spec n n le_rfl
  have ha (v : Fin n) := (hm v).mpr v.isLt
  have he : (Data.vertices n n le_rfl).val.toFinset = univ := by
    ext v
    simp [ha]
  let s : State n := ((fill n (none : Option (Fin n)) n).val,[])
  have hf (x : Fin n) : Fresh s x := by
    intro y
    simp [s,fill_get]
  obtain ⟨hd,hmem,_,hl⟩ := visit_spec r _ s hn (by simp [s]) (fun x _ => hf x)
  rw [← List.sum_toFinset _ hn,he] at hl
  refine ⟨hd,fun x y => ?_,?_⟩
  · simpa [s,ha] using hmem x y
  simpa [s,cells] using hl

theorem load_spec (n : ℕ) (es : List (Arc n)) :
    let z := load n es
    z.val.Valid ∧ z.val.rel = (fun u v => (u,v) ∈ es) ∧
      z.val.vs.length = n ∧ z.val.es.length ≤ es.length := by
  obtain ⟨hn,hm,hl,_⟩ := Data.vertices_spec n n le_rfl
  obtain ⟨hd,hmem,hsize⟩ := all_rows (build n es).val
  rw [build_cells] at hsize
  simp only [load,Code.val_bind,Code.val_pure]
  refine ⟨⟨⟨hn,fun v => (hm v).mpr v.isLt⟩,hd⟩,?_,hl,hsize⟩
  funext u v
  exact propext ((hmem u v).trans (build_mem es u v))

theorem load_valid (n : ℕ) (es : List (Arc n)) : (load n es).val.Valid :=
  (load_spec n es).1

theorem load_rel (n : ℕ) (es : List (Arc n)) :
    (load n es).val.rel = fun u v => (u,v) ∈ es :=
  (load_spec n es).2.1

theorem load_vol (n : ℕ) (es : List (Arc n)) :
    (load n es).val.vol ≤ n+es.length+1 := by
  obtain ⟨_,_,hl,he⟩ := load_spec n es
  rw [Data.vol,hl]
  omega

section Storage

/-- Every intermediate row table in the build pass has exactly one
target cell per input occurrence already processed. -/
theorem build_prefix (es L R : List (Arc n)) (he : es = L ++ R) :
    cells (build n L).val = L.length ∧ cells (build n L).val ≤ cells (build n es).val := by
  simp [build_cells,he]

private theorem push_extends (L : List (Arc n)) (r : Rows n) (u : Fin n) :
    r.get u <:+ (L.foldl push r).get u := by
  induction L generalizing r with
  | nil => exact List.suffix_refl _
  | cons a L ih =>
    rw [List.foldl_cons]
    refine List.IsSuffix.trans ?_ (ih _)
    rw [push,get_set]
    split
    · subst u; exact List.suffix_cons _ _
    exact List.suffix_refl _

theorem build_suffix (es L R : List (Arc n)) (he : es = L ++ R) (u : Fin n) :
    (build n L).val.get u <:+ (build n es).val.get u := by
  simp only [he,build,Code.val_bind,Code.val_scan,List.foldl_append]
  exact push_extends _ _ _

private theorem row_extends (u : Fin n) (L : List (Fin n)) (s : State n) :
    s.2 <:+ (L.foldl (emit u) s).2 := by
  induction L generalizing s with
  | nil => exact List.suffix_refl _
  | cons v L ih =>
    rw [List.foldl_cons]
    refine List.IsSuffix.trans ?_ (ih _)
    unfold emit
    split
    · exact List.suffix_refl _
    exact List.suffix_cons _ _

private theorem visit_extends (r : Rows n) (vs : List (Fin n)) (s : State n) :
    s.2 <:+ (visit r vs s).val.2 := by
  induction vs generalizing s with
  | nil => exact List.suffix_refl _
  | cons u us ih =>
    rw [visit,Code.val_bind,Code.val_scan]
    exact (row_extends _ _ _).trans (ih _)

private theorem visit_append (r : Rows n) (vs us : List (Fin n)) (s : State n) :
    (visit r (vs ++ us) s).val = (visit r us (visit r vs s).val).val := by
  induction vs generalizing s with
  | nil => rfl
  | cons u vs ih =>
    rw [List.cons_append,visit,Code.val_bind,ih]
    rfl

/-- Stop at any point in any row. The output list so far is a suffix of
the final one. Every successful emission adds a single cell. -/
theorem output_prefix (es : List (Arc n)) (vs : List (Fin n)) (u : Fin n)
    (us L R : List (Fin n)) (hv : (Data.vertices n n le_rfl).val = vs ++ u::us)
    (hr : (build n es).val.get u = L ++ R) :
    let s := ((fill n (none : Option (Fin n)) n).val, ([] : List (Arc n)))
    let z := (visit (build n es).val vs s).val
    (Code.scan (emit u) L z).val.2 <:+ (load n es).val.es := by
  simp only [load,Code.val_bind,Code.val_pure,Code.val_scan,hv]
  rw [visit_append,visit,Code.val_bind,Code.val_scan,hr,List.foldl_append]
  exact (row_extends _ _ _).trans (visit_extends _ _ _)

/-- Simultaneously reserve both vectors, the input and output lists,
the vertex list and all bucket entries. Each entry is one record of
bounded size, including the next pointer for a list cell. -/
def storage (n : ℕ) (es : List (Arc n)) : ℕ :=
  (build n es).val.toArray.size + (fill n (none : Option (Fin n)) n).val.toArray.size +
    es.length + (load n es).val.es.length +
    (load n es).val.vs.length + cells (build n es).val

theorem load_storage (n : ℕ) (es : List (Arc n)) :
    storage n es ≤ 3*n + 3*es.length := by
  obtain ⟨_,_,hl,he⟩ := load_spec n es
  rw [storage,hl,build_cells,Vector.size_toArray,Vector.size_toArray]
  omega

/-- Count one control record per pending return. -/
def depth {A : Type} : {B : Type} → Code.Stack A B → ℕ
  | _, .nil => 0
  | _, .push _ tail => depth tail + 1

def frames {A : Type} : Code.Config A → ℕ
  | .run _ s => depth s
  | .done _ => 0

private theorem step_frames (c : Code.Config A) :
    frames (Code.next c) ≤ frames c + 1 := by
  cases c with
  | done => exact Nat.zero_le _
  | run p s =>
    cases p with
    | ret =>
      cases s with
      | nil => exact Nat.zero_le _
      | push pc tail => exact (Nat.le_succ _).trans (Nat.le_succ _)
    | step => exact Nat.le_succ _
    | call => exact le_rfl

private theorem steps_frames (p : Code A) (i : ℕ) :
    frames (Code.next^[i] (.run p .nil)) ≤ p.time := by
  by_cases h : i ≤ p.time
  · refine le_trans ?_ h
    clear h
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (step_frames _).trans (Nat.succ_le_succ ih)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
  clear h
  rw [Nat.add_comm,Function.iterate_add_apply,(Code.first p).1]
  have he : Code.next^[j] (.done p.val) = .done p.val := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih]; rfl
  rw [he]
  exact Nat.zero_le _

/-- Data capacity plus control frames at any point in the indexed run. -/
theorem load_space (n : ℕ) (es : List (Arc n)) (i : ℕ) :
    storage n es + frames (Code.next^[i] (.run (load n es) .nil)) ≤
    11*n + 5*es.length + 11 := by
  have h := steps_frames (load n es) i
  rw [load_time_eq] at h
  have := load_storage n es
  omega

end Storage

end DFVS.Indexed.Buckets
