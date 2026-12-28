import DFVS.RamTicketScalar

/-! # Program for parsing the two unary counters

The decoder visits a single bit per call. It then writes the layer
vectors to two short indexed banks and checks the sums by a scan.
The accepted profile closes over these banks, so its width and deletion
functions are single indexed reads with a bounds test.
-/
namespace DFVS.RamTicket
open Indexed Finset
variable {h b : ℕ}

def parseBits : ℕ → ℕ → Code (List ℕ)
  | 0, _ => .ret []
  | k+1, n => do
    let xs ← parseBits k (n/2)
    return if n%2 = 0 then bump xs else 0 :: xs

@[simp] theorem parseBits_val (k n : ℕ) : (parseBits k n).val = (unpack k n).1 := by
  induction k generalizing n <;> simp_all [parseBits,unpack]

@[simp] theorem parseBits_time (k n : ℕ) : (parseBits k n).time = 2*k+1 := by
  induction k generalizing n <;> simp_all [parseBits]
  omega

def store (d : ℕ) (xs : List ℕ) : Code (Array ℕ) :=
  Code.scan (fun a x => a.push (x+d)) xs #[]

theorem store_val (d : ℕ) (xs : List ℕ) :
    (store d xs).val = (xs.map (· + d)).toArray := by
  have aux (a : Array ℕ) :
      (xs.foldl (fun a x => a.push (x+d)) a).toList = a.toList ++ xs.map (· + d) := by
    induction xs generalizing a with
    | nil => simp
    | cons _ _ _ => simp
  rw [store,Code.val_scan,← Array.toArray_toList (xs := List.foldl _ _ _),aux]
  simp

@[simp] theorem store_size (d : ℕ) (xs : List ℕ) : (store d xs).val.size = xs.length := by
  simp [store_val]

@[simp] theorem store_time (d : ℕ) (xs : List ℕ) : (store d xs).time = xs.length+1 :=
  Code.time_scan _ _ _

def cell (a : Array ℕ) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ a.size then a[j-1]'(by omega) else 0

theorem cell_store (d : ℕ) (xs : List ℕ) :
    cell (store d xs).val = read d xs := by
  funext j
  rw [cell,read,store_val]
  by_cases he : 1 ≤ j ∧ j ≤ xs.length
  · rw [dif_pos he,dif_pos (by simpa using he)]
    simp
  · rw [dif_neg he,dif_neg (by simpa using he)]

private def total (a : Array ℕ) : Code ℕ :=
  span (fun j => .ret (cell a j)) 1 a.size

private theorem total_val (a : Array ℕ) :
    (total a).val = ∑ j ∈ Icc 1 a.size, cell a j := by
  by_cases h : 1 ≤ a.size
  · simpa [total] using span_Icc (fun j => .ret (cell a j)) 1 _ h
  · simp [total,show a.size = 0 by omega,span]

private theorem total_time (a : Array ℕ) : (total a).time ≤ a.size*4+1 :=
  span_time _ _ _ 1 (fun _ _ => le_rfl)

private def validate (h b : ℕ) (a z : Array ℕ)
    (hp : ∀ j ∈ Icc 1 a.size, 0 < cell a j) : Code (Option (Profile h b)) := do
  let s ← attach (total a)
  let t ← attach (total z)
  if hcheck : a.size ≤ h ∧ z.size = a.size ∧ s.val = h ∧ t.val ≤ b then
    return some {
      H := a.size
      w := cell a
      z := cell z
      ht := hcheck.1
      pos := hp
      sw := (s.property.trans (total_val _)).symm.trans hcheck.2.2.1
      sz := by
        rw [← hcheck.2.1,← total_val,← t.property]
        exact hcheck.2.2.2
      pad := by
        intro j hj
        have hx : ¬ (1 ≤ j ∧ j ≤ a.size) := mt mem_Icc.mpr hj
        have hy : ¬ (1 ≤ j ∧ j ≤ z.size) := by rwa [hcheck.2.1]
        exact ⟨dif_neg hx,dif_neg hy⟩ }
  else return none

private theorem validate_val (h b : ℕ) (xs ys : List ℕ) (a z : Array ℕ)
    (ha : a = (store 1 xs).val) (hz : z = (store 0 ys).val)
    (hp : ∀ j ∈ Icc 1 a.size, 0 < cell a j) :
    (validate h b a z hp).val = parse h b xs ys := by
  subst a z
  simp only [validate,Code.val_bind,val_attach,total_val,store_size,cell_store,parse]
  by_cases e : ys.length = xs.length
  · simp only [e]
    split <;> rfl
  · simp [e]

private theorem validate_time (h b : ℕ) (a z : Array ℕ)
    (hp : ∀ j ∈ Icc 1 a.size, 0 < cell a j) :
    (validate h b a z hp).time ≤ a.size*4+z.size*4+5 := by
  have ha := total_time a
  have hz := total_time z
  simp only [validate,Code.time_bind,time_attach]
  split <;> rw [Code.time_pure] <;> omega

def parser (a : Outer h b) : Code (Option (Profile h b)) := do
  let xs ← parseBits h a.1
  let ys ← parseBits (h+b) a.2
  let w ← attach (store 1 xs)
  let z ← attach (store 0 ys)
  validate h b w.val z.val (by
    rw [w.property,store_size,cell_store]
    intro j hj
    rw [read,dif_pos (mem_Icc.mp hj)]
    exact Nat.succ_pos _)

theorem parser_val (a : Outer h b) : (parser a).val = (parseOuter a).1 := by
  simp only [parser,Code.val_bind,parseOuter]
  rw [← parseBits_val,← parseBits_val]
  apply validate_val _ _ _ _ _ _ (val_attach _) (val_attach _)

theorem parser_time (a : Outer h b) : (parser a).time ≤ 16*(h+b+1) := by
  simp only [parser,Code.time_bind,parseBits_time,parseBits_val,time_attach,store_time]
  have hx := unpack_length h a.1
  have hy := unpack_length (h+b) a.2
  have h₁ := validate_time h b
    (attach (store 1 (parseBits h a.1).val)).val.val
    (attach (store 0 (parseBits (h+b) a.2).val)).val.val
    (by
      rw [val_attach,store_size,cell_store]
      intro j hj
      rw [read,dif_pos (mem_Icc.mp hj)]
      exact Nat.succ_pos _)
  have h₂ := h₁.trans (show _ ≤ (unpack h a.1).1.length*4 +
      (unpack (h+b) a.2).1.length*4+5 from by simp only [val_attach,store_size,parseBits_val,le_refl])
  simp only [val_attach] at h₂ ⊢
  omega

end DFVS.RamTicket
