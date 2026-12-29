import CheckSet
import Replies
import TicketCredit
import WalkRun

/-! # Checking the proposals in the order of the ticket program -/
namespace DFVS.Flat.TicketSearch
open Slots (Words BankAt GraphAt Reply width)
open Induce (Mem)
open Indexed (Mask Code)
open RamTicket

variable {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {q b h : ℕ}
  {d : Indexed.Data V} {W : Mask V} {M N : Mem}

structure Ready (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) (M : Mem) : Prop where
  words : Words (width q) M
  graph : GraphAt M key d (8*q)
  forbidden : BankAt M key W (14*q)

def fee (d : Indexed.Data V) (W : Mask V) : Option (Mask V) → Branch h b → ℕ
  | some _, _ => 1
  | none, r =>
    (prepare r.1).time + WalkRun.charge d W r +
      WalkState.endpoints d + CheckSet.charge d (d.proposal W r) + 2

theorem fee_le (hd : d.Valid) (W : Mask V) (a : Option (Mask V)) (r : Branch h b) :
    fee d W a r ≤ 33*(d.visit W a r).time := by
  cases a with
  | some X => exact show 1 ≤ 33*1 by decide
  | none =>
    have := WalkRun.charge_le hd W r
    have := CheckSet.lower d W (d.proposal W r) b
    have := CheckSet.charge_le d W (d.proposal W r) b
    simp only [fee,Indexed.Data.visit,Code.time_bind,Indexed.Data.proposal,(WalkState.update_eq d).2] at *
    omega

def bill (d : Indexed.Data V) (W : Mask V) : Option (Mask V) → List (Branch h b) → ℕ
  | _, [] => 0
  | a, r :: rs => fee d W a r + bill d W (d.visit W a r).val rs

theorem bill_le (hd : d.Valid) (W : Mask V) (a : Option (Mask V)) (rs : List (Branch h b)) :
    bill d W a rs ≤ 33*TicketCost.body (d.visit W) a rs := by
  induction rs generalizing a with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    rw [bill,TicketCost.body,Nat.mul_add]
    exact Nat.add_le_add (fee_le hd W a r) (ih _)

def charge (d : Indexed.Data V) (W : Mask V) (b : ℕ) :=
  let L := schedule (d.card W).val b
  (d.disjoint W b).time - TicketCost.body (d.visit W) none L +
    TicketCredit.overhead (d.card W).val b + bill d W none L

theorem charge_le (hd : d.Valid) (W : Mask V) (b : ℕ) :
    charge d W b ≤ 33*(d.disjoint W b).time := by
  have := TicketCredit.paid (h := (d.card W).val) (b := b) (d.visit W) none
  have := TicketCost.paid (h := (d.card W).val) (b := b) (d.visit W) none
  have := bill_le hd W none (schedule (d.card W).val b)
  simp only [charge,Indexed.Data.disjoint,Code.time_bind]
  omega

end DFVS.Flat.TicketSearch
