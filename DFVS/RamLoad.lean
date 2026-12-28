import DFVS.RamData

/-!
# Loading numbered vertices and arbitrary arc lists

An ordered pair of vertex words indexes the duplicate bit. We first
clear just the addresses occurring in the input. A second scan emits
each distinct pair once. Thus the number of reads and writes is linear
even when many input arcs are identical. The address space allows all
ordered pairs and only addresses present in the input are touched.
-/
namespace DFVS.Indexed.Data
open Function

def vertices (n : ℕ) : (j : ℕ) → j ≤ n → Code (List (Fin n))
  | 0, _ => pure []
  | j+1, h => do
    let L ← vertices n j (Nat.le_of_succ_le h)
    return ⟨j,h⟩ :: L

theorem vertices_spec (n j : ℕ) (h : j ≤ n) :
    let L := (vertices n j h).val
    L.Nodup ∧ (∀ v, v ∈ L ↔ v.val < j) ∧ L.length = j ∧ (vertices n j h).time = 2*j+1 := by
  induction j with
  | zero => simp [vertices]
  | succ j ih =>
    obtain ⟨hn,hm,hl,ht⟩ := ih (Nat.le_of_succ_le h)
    simp only [vertices,Code.val_bind,Code.val_pure,Code.time_bind,Code.time_pure,
      List.nodup_cons,hm,List.mem_cons,List.length_cons,hl,ht]
    refine ⟨⟨lt_irrefl _,hn⟩,?_,trivial,by omega⟩
    intro v
    rw [Fin.ext_iff]
    simp only
    omega

section
variable {α : Type} [DecidableEq α]

private def clearBit (s : Mask α) (a : α) := update s a false

private theorem cleared (L : List α) (s : Mask α) (v : α) :
    L.foldl clearBit s v = if v ∈ L then false else s v := by
  induction L generalizing s with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons,ih]
    by_cases hv : v = a
    · subst v; simp [clearBit]
    simp [hv,clearBit]

private def emit (z : Mask α × List α) (a : α) :=
  if z.1 a then z else (update z.1 a true,a::z.2)

/-- No assumption on the initial marks is needed. Entries with stale
marks can only be skipped when they were already marked on entry. -/
private theorem emit_spec (L : List α) (s : Mask α) (R : List α) (hn : R.Nodup)
    (hs : ∀ a ∈ R, s a = true) :
    let Z := (L.foldl emit (s,R)).2
    Z.Nodup ∧ (∀ a, a ∈ Z ↔ a ∈ R ∨ a ∈ L ∧ s a = false) ∧
    Z.length ≤ R.length + L.length := by
  induction L generalizing s R with
  | nil => simp [hn]
  | cons a L ih =>
    rw [List.foldl_cons]
    cases h : s a with
    | true =>
      obtain ⟨hz,hm,hl⟩ := ih s R hn hs
      simp only [emit,h,↓reduceIte]
      refine ⟨hz,?_,?_⟩
      · intro x
        rw [hm,List.mem_cons]
        by_cases hx : x = a
        · subst x; simp [h]
        simp [hx]
      rw [List.length_cons]
      omega
    | false =>
      have ha : a ∉ R := fun he => Bool.false_ne_true (h.symm.trans (hs _ he))
      have hn' := List.nodup_cons.mpr ⟨ha,hn⟩
      have hs' : ∀ x ∈ a::R, update s a true x = true := by
        intro x hx
        by_cases e : x = a
        · simp [e]
        rw [update_of_ne e]
        exact hs x ((List.mem_cons.mp hx).resolve_left e)
      obtain ⟨hz,hm,hl⟩ := ih _ _ hn' hs'
      simp only [emit,h,Bool.false_eq_true,↓reduceIte]
      refine ⟨hz,?_,?_⟩
      · intro x
        rw [hm,List.mem_cons,List.mem_cons]
        by_cases hx : x = a
        · subst x; simp [h]
        simp [hx]
      rw [List.length_cons] at hl ⊢
      omega

end

/-- Include all vertices, even those absent from the list of arcs. -/
def loadFrom (n : ℕ) (es : List (Fin n × Fin n)) (scratch : Mask (Fin n × Fin n)) :
    Code (Data (Fin n)) := do
  let vs ← vertices n n le_rfl
  let s ← Code.scan clearBit es scratch
  let out ← Code.scan emit es (s,[])
  return ⟨vs,out.2⟩

theorem loadFrom_spec (n : ℕ) (es : List (Fin n × Fin n)) (scratch : Mask (Fin n × Fin n)) :
    let z := loadFrom n es scratch
    z.val.Valid ∧ z.val.rel = (fun u v => (u,v) ∈ es) ∧
      z.val.vol ≤ n+es.length+1 ∧ z.time = 2*n+2*es.length+7 := by
  obtain ⟨hn,hm,hl,ht⟩ := vertices_spec n n le_rfl
  obtain ⟨hd,hmem,hsize⟩ := emit_spec es (es.foldl clearBit scratch) [] (by simp) (by simp)
  simp only [loadFrom,Code.val_bind,Code.val_scan,Code.val_pure,Code.time_bind,
    Code.time_scan,Code.time_pure,ht]
  refine ⟨⟨⟨hn,fun v => (hm v).mpr v.isLt⟩,hd⟩,?_,?_,by omega⟩
  · funext u v
    apply propext
    simp only [rel,hmem,cleared,List.not_mem_nil,false_or]
    exact ⟨And.left,fun h => ⟨h,if_pos h⟩⟩
  simp only [vol,hl]
  simp only [List.length_nil] at hsize
  omega

def load (n : ℕ) (es : List (Fin n × Fin n)) : Code (Data (Fin n)) := loadFrom n es zero

theorem load_valid (n : ℕ) (es : List (Fin n × Fin n)) : (load n es).val.Valid :=
  (loadFrom_spec n es zero).1

theorem load_rel (n : ℕ) (es : List (Fin n × Fin n)) :
    (load n es).val.rel = fun u v => (u,v) ∈ es :=
  (loadFrom_spec n es zero).2.1

theorem load_vol (n : ℕ) (es : List (Fin n × Fin n)) :
    (load n es).val.vol ≤ n+es.length+1 :=
  (loadFrom_spec n es zero).2.2.1

theorem load_time (n : ℕ) (es : List (Fin n × Fin n)) :
    (load n es).time ≤ 16*(n+es.length+1) := by
  rw [load,(loadFrom_spec n es zero).2.2.2]
  omega

end DFVS.Indexed.Data
