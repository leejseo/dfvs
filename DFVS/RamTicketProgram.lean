import DFVS.RamTicketInner
import DFVS.RamTicketParse

/-!
# The branch generator as a program with subroutine calls

The only long outer counter has 2h+b bits plus a sentinel bit. One
division and remainder recover a pair of bit vectors. The profile is
checked before the ticket loops begin. The inner program enumerates
one digit at a time and returns to the surrounding loop after visiting
that digit's descendants. It never counts through the product of the
radices. The schedule list is used only to state and prove the result.
-/
namespace DFVS.RamTicket
open Indexed

variable {α : Type} {h b : ℕ}

/-- Split the current counter at the boundary between the two fields. -/
private def fields (h b k : ℕ) (hk : k < (outer h b).limit) : Outer h b :=
  let r := power (h+b)
  (⟨k / r, by
    have he : k < 2^h * 2^(h+b) := hk
    rw [show r = 2^(h+b) from power_eq _]
    rw [Nat.mul_comm] at he
    exact Nat.div_lt_of_lt_mul he⟩,
   ⟨k % r,by rw [show r = 2^(h+b) from power_eq _]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)

private theorem fields_eq (i : Fin (outer h b).limit) :
    fields h b i.val i.isLt = ((outer h b).decode i).1 := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [fields,power_eq] <;> rfl

private def batch (visit : α → Branch h b → Code α) (s : α) (a : Outer h b) : Code α := do
  let r ← parser a
  match r with
  | none => return s
  | some p => tickets p (fun z t => visit z ⟨p,t⟩) s

private theorem batch_val (visit : α → Branch h b → Code α) (s : α) (a : Outer h b) :
    (batch visit s a).val = (group a).foldl (fun z q => (visit z q).val) s := by
  simp only [batch,Code.val_bind,parser_val,group]
  cases (parseOuter a).1
  · rfl
  next p =>
    rw [List.foldl_map]
    exact (tickets_spec p).val _ _

private theorem batch_time (visit : α → Branch h b → Code α) {C : ℕ}
    (hc : ∀ z q, (visit z q).time ≤ C) (s : α) (a : Outer h b) :
    (batch visit s a).time ≤
      16*(h+b+1)+2 + (group a).length * (C+2^(12*(h+b+1))) := by
  have hp := parser_time a
  simp only [batch,Code.time_bind,parser_val,group]
  cases (parseOuter a).1
  · simp only [Code.time_pure,List.length_nil,zero_mul]
    omega
  next p =>
    have ht := (tickets_spec p).time (fun z t => visit z ⟨p,t⟩) s (C := C)
      (fun z t => hc z ⟨p,t⟩)
    rw [List.length_map]
    dsimp only
    omega

/-- Each call returns its updated accumulator before the next profile
is considered. No stack frame is retained for a completed profile. -/
private def countdown (visit : α → Branch h b → Code α) :
    (k : ℕ) → k ≤ (outer h b).limit → α → Code α
  | 0, _, s => .ret s
  | k+1, hk, s => .step fun _ => do
    let y ← batch visit s (fields h b k hk)
    countdown visit k (Nat.le_of_succ_le hk) y

private def block (h b k : ℕ) (hk : k ≤ (outer h b).limit) : List (Branch h b) :=
  (List.ofFn (fun i : Fin k => fields h b i.val (i.isLt.trans_le hk))).reverse.flatMap group

private theorem block_succ (k : ℕ) (hk : k+1 ≤ (outer h b).limit) :
    block h b (k+1) hk =
    group (fields h b k hk) ++ block h b k (Nat.le_of_succ_le hk) := by
  rw [block,List.ofFn_succ',List.concat_eq_append,List.reverse_append]
  rfl

private theorem block_all (h b : ℕ) :
    block h b (outer h b).limit le_rfl = schedule h b := by
  simp only [schedule,Index.order,List.map_reverse,List.map_ofFn,Function.comp_def,block,fields_eq]

private theorem countdown_val (visit : α → Branch h b → Code α)
    (k : ℕ) (hk : k ≤ (outer h b).limit) (s : α) :
    (countdown visit k hk s).val = (block h b k hk).foldl (fun z q => (visit z q).val) s := by
  induction k generalizing s with
  | zero => simp [countdown,block]
  | succ k ih => rw [countdown,Code.val_step,Code.val_bind,ih,batch_val,block_succ,List.foldl_append]

private theorem countdown_time (visit : α → Branch h b → Code α)
    {C : ℕ} (hc : ∀ z q, (visit z q).time ≤ C)
    (k : ℕ) (hk : k ≤ (outer h b).limit) (s : α) :
    (countdown visit k hk s).time ≤
      k*(16*(h+b+1)+4)+1 + (block h b k hk).length * (C+2^(12*(h+b+1))) := by
  induction k generalizing s with
  | zero => simp [countdown,block]
  | succ k ih =>
    have ht := batch_time visit hc s (fields h b k hk)
    have hu := ih (Nat.le_of_succ_le hk) (batch visit s (fields h b k hk)).val
    rw [countdown,Code.time_step,Code.time_bind,block_succ,List.length_append,
      add_mul (group _).length,Nat.succ_mul k]
    omega

def program (h b : ℕ) (visit : α → Branch h b → Code α) (init : α) : Code α :=
  .step fun _ => countdown visit (power (2*h+b)) (by rw [power_eq,outer_limit]) init

theorem program_val (visit : α → Branch h b → Code α) (init : α) :
    (program h b visit init).val = (schedule h b).foldl (fun a q => (visit a q).val) init := by
  have he : power (2*h+b) = (outer h b).limit := (power_eq _).trans (outer_limit h b).symm
  rw [program,Code.val_step,countdown_val]
  simp only [he,block_all]

/-- Separating the callback cost leaves only a linear factor in the
number of valid tickets, plus a scan of the two outer counters. -/
theorem program_exact_bound (visit : α → Branch h b → Code α) (init : α) {C : ℕ}
    (hc : ∀ z q, (visit z q).time ≤ C) :
    (program h b visit init).time ≤
      2^(2*h+b)*(16*(h+b+1)+4)+2 + (schedule h b).length * (C+2^(12*(h+b+1))) := by
  rw [program,Code.time_step]
  have ht := countdown_time visit hc (outer h b).limit le_rfl init
  rw [block_all] at ht
  have he : power (2*h+b) = (outer h b).limit := (power_eq _).trans (outer_limit h b).symm
  simp only [he]
  rw [← outer_limit]
  omega

private theorem overhead (h b : ℕ) :
    2^(2*h+b)*(16*(h+b+1)+4)+2 +
      (schedule h b).length * 2^(12*(h+b+1)) ≤ 2^(b*logStar h+100*(h+b+1)) := by
  let A := b*logStar h + 24*(h+b)
  let B := 12*(h+b+1)
  have hp : 2^(2*h+b) ≤ 2^A := Nat.pow_le_pow_right (by decide) (by unfold A; omega)
  have hq : 16*(h+b+1)+4 ≤ 2^B := by
    have hv : h+b+1 ≤ 2^(h+b) := Nat.lt_two_pow_self
    have hu : 2^(5+(h+b)) ≤ 2^B := Nat.pow_le_pow_right (by decide) (by unfold B; omega)
    rw [pow_add 2 5] at hu
    omega
  have hu : 2^(A+B+2) ≤ 2^(b*logStar h+100*(h+b+1)) :=
    Nat.pow_le_pow_right (by decide) (by unfold A B; omega)
  rw [pow_add 2 (A+B) 2,pow_add 2 A B] at hu
  have hw : (schedule h b).length ≤ 2^A := schedule_sharp h b
  have h₁ := Nat.mul_le_mul hp hq
  have h₂ := Nat.mul_le_mul_right (2^B) hw
  have h₃ : 0 < 2^A * 2^B := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  change _ + (schedule h b).length * 2^B ≤ _
  omega

theorem program_time (visit : α → Branch h b → Code α) (init : α) {C : ℕ}
    (hc : ∀ z q, (visit z q).time ≤ C) :
    (program h b visit init).time ≤
      2^(b*logStar h + 100*(h+b+1)) + (schedule h b).length * C := by
  refine (program_exact_bound visit init hc).trans ?_
  rw [mul_add (schedule h b).length]
  have ht := overhead h b
  omega

end DFVS.RamTicket
