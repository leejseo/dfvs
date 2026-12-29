import TicketMachine

/-! # Total ticket charge with the linked controller -/
namespace DFVS.Flat.TicketMachine
open RamTicket
open TicketCost (body)
open TicketDigits (outerDigits)
open Indexed (Code Mask)
open private fields batch batch_val countdown from DFVS.RamTicketProgram
open private codes codes_all codes_succ from TicketCredit

variable {α : Type} {h b : ℕ}

open TicketCore (fee)

theorem inner (p : Profile h b) (f : α → p.Ticket → Code α) (a : α) :
    ProfileScore.cost p.H + FuseStep.cost p +
      Mixed.cost (TicketSupply.supply p).val + 32*body f a (ticket p).order ≤
      32*(tickets p f a).time + 7 := by
  have hs := TicketSupply.supply_time p f a
  have hp := (TicketCredit.Paid.tickets_paid p).time f a
  have hc := TicketCredit.cost_le (TicketDigits.layout p).maxima
  have ha := FuseStep.cost_le p
  unfold MixedFeed.cost at hc
  rw [TicketSupply.supply_val]
  omega

theorem batch_charge (f : α → Branch h b → Code α) (a : α) (x : Outer h b) :
    fee x + 32*body f a (group x) ≤ 32*(batch f a x).time := by
  have hp := ProfileParse.cost_le x
  have hl : 6 ≤ (parser x).time := by
    simp only [parser,Code.time_bind,parseBits_time,time_attach,store_time]
    omega
  simp only [batch,Code.time_bind,group,← parser_val,fee,ProfileCopy.cost,ProfileMachine.cost]
  cases (parser x).val
  · simp only [Code.time_pure,body]
    omega
  next p =>
    have ht := inner p (fun z t => f z ⟨p,t⟩) a
    unfold Mixed.cost at ht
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

theorem paid (f : α → Branch h b → Code α) (a : α) :
    cost h b + 32*body f a (schedule h b) ≤ 32*(RamTicket.program h b f a).time := by
  have he : power (2*h+b) = (outer h b).limit := (power_eq _).trans (outer_limit h b).symm
  have ht := countdown_charge f (outer h b).limit le_rfl a
  rw [codes_all] at ht
  have ho := TicketCredit.outer_le h b
  have len : (outerDigits h b).maxima.length = 2 := rfl
  rw [MixedFeed.cost,Mixed.cost,len] at ho
  rw [RamTicket.program,Code.time_step,cost,TicketCore.clock,schedule]
  simp only [he]
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}

/-- The count of W, call and return, all nonworker work and the
complete bill of the worker transitions in schedule order. -/
def charge (d : Indexed.Data V) (W : Mask V) (b : ℕ) :=
  let h := (d.card W).val
  (d.card W).time + 1 + cost h b + TicketSearch.bill d W none (schedule h b)

theorem charge_le (hd : d.Valid) (W : Mask V) (b : ℕ) :
    charge d W b ≤ 33*(d.disjoint W b).time := by
  have := paid (h := (d.card W).val) (b := b) (d.visit W) none
  have := TicketSearch.bill_le hd W none (schedule (d.card W).val b)
  simp only [charge,Indexed.Data.disjoint,Code.time_bind]
  omega

end DFVS.Flat.TicketMachine
