import RadixBatch

/-!
# Joint charge of field parsing, command construction and counters

The charge includes the score instructions, the remaining command builder, each scalar run and both
copies. No setup bound for a mathematical enumeration list is needed.
-/
namespace DFVS.Flat.RadixBatch
open RamTicket
open TicketCost (body)
open TicketDigits (outerDigits)
open Indexed (Code Mask)
open private fields batch batch_val countdown from DFVS.RamTicketProgram
open private codes codes_all codes_succ from TicketCredit

variable {α : Type} {h b : ℕ}

def prepareCost (p : Profile h b) :=
  ProfileScore.cost p.H + (RadixList.commands (prepare p).val []).time + 1 +
    RadixList.cost (RadixList.build p).val

theorem preparation (p : Profile h b) :
    prepareCost p ≤ 8*(TicketSupply.supply p).time := by
  rw [prepareCost,RadixList.build,Code.val_bind,TicketSupply.supply,Code.time_bind]
  have := (RadixList.specification (prepare p).val).time [] []
  have := ProfileScore.cost_le p
  omega

def fee (x : Outer h b) := ProfileParse.cost h b + 2 +
  match (parser x).val with
  | none => 0
  | some p => prepareCost p +
      Mixed.cost (TicketSupply.supply p).val

theorem inner (p : Profile h b) (f : α → p.Ticket → Code α) (a : α) :
    prepareCost p +
      Mixed.cost (TicketSupply.supply p).val + 26*body f a (ticket p).order ≤
      26*(tickets p f a).time + 7 := by
  have hs := TicketSupply.supply_time p f a
  have hp := (TicketCredit.Paid.tickets_paid p).time f a
  have hc := TicketCredit.cost_le (TicketDigits.layout p).maxima
  have ha := preparation p
  unfold MixedFeed.cost at hc
  rw [TicketSupply.supply_val]
  omega

theorem batch_charge (f : α → Branch h b → Code α) (a : α) (x : Outer h b) :
    fee x + 32*body f a (group x) ≤ 32*(batch f a x).time := by
  have hp := ProfileParse.cost_le x
  simp only [batch,Code.time_bind,group,← parser_val,fee]
  cases (parser x).val
  · simp only [Code.time_pure,body]
    omega
  next p =>
    have ht := inner p (fun z t => f z ⟨p,t⟩) a
    have hv := (TicketCost.Pays.tickets_paid p).time (fun z t => f z ⟨p,t⟩) a
    simp only [TicketCost.body_map]
    omega

private theorem countdown_charge (f : α → Branch h b → Code α)
    (k : ℕ) (hk : k ≤ (outer h b).limit) (a : α) :
    43*k + ((codes h b k hk).map fee).sum +
      32*body f a ((codes h b k hk).flatMap group) ≤ 32*(countdown f k hk a).time := by
  induction k generalizing a with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [countdown,Code.time_step,Code.time_bind,codes_succ,List.map_cons,List.sum_cons,
      List.flatMap_cons,TicketCost.body_append,← batch_val]
    have hc := batch_charge f a (fields h b k hk)
    have ht := ih (Nat.le_of_succ_le hk) (batch f a (fields h b k hk)).val
    omega

def overhead (h b : ℕ) :=
  9 + Mixed.cost (outerDigits h b).maxima + ((outer h b).order.map fee).sum

theorem paid (f : α → Branch h b → Code α) (a : α) :
    overhead h b + 32*body f a (schedule h b) ≤ 32*(program h b f a).time := by
  have he : power (2*h+b) = (outer h b).limit := (power_eq _).trans (outer_limit h b).symm
  have ht := countdown_charge f (outer h b).limit le_rfl a
  rw [codes_all] at ht
  have ho := TicketCredit.outer_le h b
  have len : (outerDigits h b).maxima.length = 2 := rfl
  rw [MixedFeed.cost,len] at ho
  rw [program,Code.time_step,overhead,schedule]
  simp only [he]
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}

/-- The count of W, call and return, all nonworker work and the
complete bill of the worker transitions in schedule order. -/
def charge (d : Indexed.Data V) (W : Mask V) (b : ℕ) :=
  let h := (d.card W).val
  (d.card W).time + 1 + overhead h b + TicketSearch.bill d W none (schedule h b)

theorem charge_le (hd : d.Valid) (W : Mask V) (b : ℕ) :
    charge d W b ≤ 33*(d.disjoint W b).time := by
  have := paid (h := (d.card W).val) (b := b) (d.visit W) none
  have := TicketSearch.bill_le hd W none (schedule (d.card W).val b)
  simp only [charge,Indexed.Data.disjoint,Code.time_bind]
  omega

end DFVS.Flat.RadixBatch
