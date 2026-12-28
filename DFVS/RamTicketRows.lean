import DFVS.RamTicketHierarchy

/-! # Listing the positions of a mixed-radix table

Every list here contains at most h keys. The countdown visits the
possible addresses in reverse order, prepending those that pass the
test. Sorted finite sets occur only in the specification.
-/
namespace DFVS.RamTicket
open Indexed Finset
variable {ι : Type}

def gather (f : ℕ → Option ι) : ℕ → List ι → Code (List ι)
  | 0, L => .ret L
  | k+1, L => .step fun _ =>
    gather f k (match f k with | none => L | some j => j::L)

theorem gather_val (f : ℕ → Option ι) (k : ℕ) (L : List ι) :
    (gather f k L).val = (List.range k).filterMap f ++ L := by
  induction k generalizing L with
  | zero => simp [gather]
  | succ k ih =>
    rw [gather,Code.val_step,ih,List.range_succ,List.filterMap_append,List.append_assoc]
    cases h : f k <;> simp [h]

@[simp] theorem gather_time (f : ℕ → Option ι) (k : ℕ) (L : List ι) :
    (gather f k L).time = k+1 := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih => rw [gather,Code.time_step,ih]

private theorem keys_sorted [LinearOrder ι] [Fintype ι] (f : ℕ → Option ι) (k : ℕ)
    (h : ∀ i j, i < j → ∀ a, f i = some a → ∀ b, f j = some b → a < b)
    (hc : ∀ a, ∃ i, i < k ∧ f i = some a) :
    (gather f k []).val = (univ : Finset ι).sort (· ≤ ·) := by
  rw [gather_val,List.append_nil]
  apply List.Pairwise.eq_of_mem_iff (List.Pairwise.filterMap f h List.pairwise_lt_range)
    (List.sortedLT_iff_pairwise.mp (sortedLT_sort _))
  intro a
  simpa [List.mem_filterMap] using hc a

def setKeys {s : Finset ℕ} (n : ℕ) (B : ℕ → Bool) (he : ∀ i, B i = true ↔ i ∈ s) :
    Code (List ↥s) := gather (fun i => if h : B i then some ⟨i,(he i).mp h⟩ else none) n []

theorem setKeys_val {s : Finset ℕ} (n : ℕ) (B : ℕ → Bool) (he : ∀ i, B i = true ↔ i ∈ s)
    (hn : ∀ i ∈ s, i < n) :
    (setKeys n B he).val = (univ : Finset ↥s).sort (· ≤ ·) := by
  apply keys_sorted
  · rintro i j hij a ha b hb
    split at ha <;> split at hb <;> try contradiction
    cases ha
    cases hb
    exact hij
  · intro a
    exact ⟨a.val,hn _ a.property,by rw [dif_pos ((he _).mpr a.property)]⟩

theorem setKeys_time {s : Finset ℕ} (n : ℕ) (B : ℕ → Bool) (he : ∀ i, B i = true ↔ i ∈ s) :
    (setKeys n B he).time = n+1 := gather_time _ _ _

def fromZero {n : ℕ} (m : ℕ) (e : m = n) : Code (List ↥(range n)) :=
  setKeys m (fun i => decide (i < m)) (by intro i; simp [e])

theorem fromZero_val {n : ℕ} (m : ℕ) (e : m = n) :
    (fromZero m e).val = (univ : Finset ↥(range n)).sort (· ≤ ·) :=
  setKeys_val _ _ _ (by simp [e])

theorem fromZero_time {n : ℕ} (m : ℕ) (e : m = n) :
    (fromZero m e).time = m+1 := setKeys_time _ _ _

def fromOne (n : ℕ) : Code (List ↥(Icc 1 n)) :=
  setKeys (n+1) (fun i => decide (1 ≤ i ∧ i ≤ n)) (by intro i; simp)

theorem fromOne_val (n : ℕ) :
    (fromOne n).val = (univ : Finset ↥(Icc 1 n)).sort (· ≤ ·) :=
  setKeys_val _ _ _ (fun _ hi => Nat.lt_succ_of_le (mem_Icc.mp hi).2)

theorem fromOne_time (n : ℕ) : (fromOne n).time = n+2 := setKeys_time _ _ _

def finKeys {n : ℕ} (f : Code ℕ) (e : f.val = n) : Code (List (Fin n)) := do
  let x ← attach f
  gather (fun i => if h : i < x.val then some ⟨i,h.trans_eq (x.property.trans e)⟩ else none)
    x.val []

theorem finKeys_val {n : ℕ} (f : Code ℕ) (e : f.val = n) :
    (finKeys f e).val = (univ : Finset (Fin n)).sort (· ≤ ·) := by
  rw [finKeys,Code.val_bind]
  apply keys_sorted
  · rintro i j hij a ha b hb
    split at ha <;> split at hb <;> try contradiction
    cases ha
    cases hb
    exact hij
  · intro a
    have h : a.val < (attach f).val.val := by rw [val_attach,e]; exact a.isLt
    exact ⟨a.val,h,by rw [dif_pos h]⟩

theorem finKeys_time {n : ℕ} (f : Code ℕ) (e : f.val = n) :
    (finKeys f e).time = f.time + (n+1)+1 := by
  simp only [finKeys,Code.time_bind,time_attach,gather_time,val_attach,e]

namespace Meta
variable {h b : ℕ} {p : Profile h b} (d : Meta p)

def rowKeys (i : ℕ) : Code (List ↥(starts p.H p.r i)) := do
  let t ← attach (periodAt i)
  setKeys (p.H+1) (d.begins i t.val)
    (fun j => by rw [t.property,periodAt_val]; exact d.begins_iff _ _)

theorem rowKeys_val (i : ℕ) :
    (d.rowKeys i).val = (univ : Finset ↥(starts p.H p.r i)).sort (· ≤ ·) := by
  rw [rowKeys,Code.val_bind]
  exact setKeys_val _ _ _ (fun _ hj => Nat.lt_succ_of_le (mem_starts.mp hj).2.1)

theorem rowKeys_time (i : ℕ) : (d.rowKeys i).time = i+3+(p.H+1+1)+1 := by
  simp only [rowKeys,Code.time_bind,time_attach,periodAt_time,setKeys_time]

end Meta
end DFVS.RamTicket
