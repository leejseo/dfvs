import TicketStored

/-! # Locating mask, cut and split digits by ordered prefix sums -/
namespace DFVS.Flat.TicketQuery
open Cslib.WordRAM Finset TicketDigits
open Induce (Mem)
open TicketPatch (R)

variable {h b w i j a : ℕ} {M : Mem} {p : Profile h b} {u : p.Ticket}
  {y : Data R}

theorem maskLength (d : p.Masks) : ((maskDigits p).encode d).length = levels p.H-1 := by
  rw [maskDigits,table_len]
  change (∑ _ : ↥(range (levels p.H-1)), (1 : ℕ)) = _
  simp

theorem cutLength (d : p.Cuts) : ((cutDigits p).encode d).length = p.H := by
  rw [cutDigits,table_len]
  change (∑ _ : ↥(Icc 1 p.H), (1 : ℕ)) = _
  simp

theorem Resident.masks (d : Resident p u w y) :
    Held w (y.regs 67) y.mem ((maskDigits p).encode u.1) := by
  have a : Held w (y.regs 67) y.mem ((maskDigits p).encode u.1 ++
    ((cutDigits p).encode u.2.1 ++ (planDigits p).encode u.2.2)) := d.held
  exact a.left

theorem Resident.cuts_plan (d : Resident p u w y) :
    Held w (y.regs 67+(levels p.H-1)) y.mem
      ((cutDigits p).encode u.2.1 ++ (planDigits p).encode u.2.2) := by
  have a : Held w (y.regs 67) y.mem ((maskDigits p).encode u.1 ++
    ((cutDigits p).encode u.2.1 ++ (planDigits p).encode u.2.2)) := d.held
  rw [← maskLength u.1]
  exact a.right

theorem Resident.mask (d : Resident p u w y) (hi : i ∈ range (levels p.H-1)) :
    Held w (y.regs 67+i) y.mem [(u.1 ⟨i,hi⟩).val] := by
  have a := d.masks
  rw [maskDigits] at a
  have r := read_table _ _ a ⟨i,hi⟩
  change Held w (y.regs 67 + ∑ k : ↥(range (levels p.H-1)),
    if k.val < i then 1 else 0) y.mem [(u.1 ⟨i,hi⟩).val] at r
  have eq : ((range (levels p.H-1)).filter (· < i)) = range i := by
    ext
    have := mem_range.mp hi
    simp;omega
  rw [sum_coe_sort _ (fun k => if k < i then 1 else 0),← card_filter,eq,card_range] at r
  exact r

theorem Resident.cut (d : Resident p u w y) (hj : j ∈ Icc 1 p.H) :
    Held w (y.regs 67+(levels p.H-1)+(j-1)) y.mem [(u.2.1 ⟨j,hj⟩).val] := by
  have a := d.cuts_plan.left
  rw [cutDigits] at a
  have r := read_table _ _ a ⟨j,hj⟩
  change Held w (y.regs 67+(levels p.H-1) + ∑ k : ↥(Icc 1 p.H),
    if k.val < j then 1 else 0) y.mem [(u.2.1 ⟨j,hj⟩).val] at r
  have eq : ((Icc 1 p.H).filter (· < j)) = Ico 1 j := by
    ext
    have := mem_Icc.mp hj
    simp;omega
  rw [sum_coe_sort _ (fun k => if k < j then 1 else 0),← card_filter,eq,Nat.card_Ico] at r
  exact r

def splitWords {i a : ℕ} (s : p.Split i a) := s.1.val :: List.ofFn (fun k => (s.2 k).val)

theorem splitVal (hi : i < levels p.H) (a : ↥(starts p.H p.r (i+1))) (s : p.Split i a) :
    (splitDigits p i hi a).encode s = splitWords s := by
  unfold splitDigits
  apply congrArg (List.cons s.1.val)
  apply entries
  intro k
  rfl

theorem splitLength (hi : i < levels p.H) (a : ↥(starts p.H p.r (i+1))) (s : p.Split i a) :
    ((splitDigits p i hi a).encode s).length = 1+p.sizeAt i a := by
  rw [splitVal,splitWords,List.length_cons,List.length_ofFn,add_comm]

def rowWords (p : Profile h b) (i j : ℕ) :=
  ∑ a ∈ starts p.H p.r (i+1), if a ≤ j then 1+p.sizeAt i a else 0

def levelWords (p : Profile h b) (i : ℕ) := ∑ k ∈ range i, rowWords p k p.H

def firstPlan (p : Profile h b) (base : ℕ) := base+(levels p.H-1)+p.H

def splitAddr (p : Profile h b) (base i a : ℕ) :=
  firstPlan p base + levelWords p i + rowWords p i (a-1)

theorem levelLength (hi : i < levels p.H)
    (d : ∀ a : ↥(starts p.H p.r (i+1)), p.Split i a) :
    ((Layout.table (splitDigits p i hi)).encode d).length = rowWords p i p.H := by
  rw [table_len]
  simp only [splitLength]
  rw [sum_coe_sort _ (fun a => 1+p.sizeAt i a),rowWords]
  exact sum_congr rfl fun a ha => (if_pos (mem_starts.mp ha).2.1).symm

theorem Resident.plan (d : Resident p u w y) (hi : i < levels p.H) :
    Held w (firstPlan p (y.regs 67) + levelWords p i) y.mem
      ((Layout.table (splitDigits p i hi)).encode (u.2.2 ⟨i,mem_range.mpr hi⟩)) := by
  have a := d.cuts_plan.right
  rw [cutLength,planDigits] at a
  have r := read_table _ _ a ⟨i,mem_range.mpr hi⟩
  simp only [levelLength] at r
  have eq : ((range (levels p.H)).filter (· < i)) = range i := by
    ext
    simp;omega
  unfold firstPlan levelWords
  rw [← eq,sum_filter,← sum_coe_sort (range (levels p.H))
    (fun a => if a < i then rowWords p a p.H else 0)]
  exact r

theorem Resident.split (d : Resident p u w y) (hi : i < levels p.H)
    (ha : a ∈ starts p.H p.r (i+1)) :
    Held w (splitAddr p (y.regs 67) i a) y.mem
      (splitWords (u.2.2 ⟨i,mem_range.mpr hi⟩ ⟨a,ha⟩)) := by
  have r := read_table _ _ (d.plan hi) ⟨a,ha⟩
  simp only [splitLength] at r
  rw [splitVal] at r
  have eq : rowWords p i (a-1) =
      ∑ b : ↥(starts p.H p.r (i+1)), if b.val < a then 1+p.sizeAt i b else 0 := by
    rw [sum_coe_sort _ (fun b => if b < a then 1+p.sizeAt i b else 0),rowWords]
    have := (mem_starts.mp ha).1
    refine sum_congr rfl fun b _ => ?_
    simp only [show b ≤ a-1 ↔ b < a by omega]
  rw [splitAddr,eq]
  exact r

end DFVS.Flat.TicketQuery
