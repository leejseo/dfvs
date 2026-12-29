import RowLive

/-! # Paying for the complete controller, including hierarchy arithmetic -/
namespace DFVS.Flat.RowControl
open RamTicket Indexed
open RadixStep (Request)

variable {h b : ℕ}

theorem prepare_lower (p : Profile h b) :
    levels p.H*(4*p.H+12)+3 ≤ (prepare p).time := by
  have low (k : ℕ) : levels p.H*(4*p.H+12)+3 ≤
      (best (score p.H (levels p.H) p.w) k).time := by
    have := ProfileScore.score_time p.H (levels p.H) p.w k
    cases k <;> simp only [best,Code.time_bind,Code.time_pure] <;> omega
  have := low (offsetCount p.H-1)
  simp only [prepare,Code.time_bind,time_attach,Code.time_pure,layout,(height_spec _).1,
    periodAt_val,← offsetCount.eq_def]
  omega

theorem control_le (p : Profile h b) :
    ProfileScore.cost p.H + cost p ≤ 14*(prepare p).time + 4*(requests p).length := by
  have hh : p.H ≤ levels p.H*p.H+1 := by
    by_cases h : levels p.H = 0
    · have := le_period_levels p.H
      rw [h,period_zero] at this
      omega
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)).trans (Nat.le_succ _)
  have hf := Nat.mul_le_mul_right (12+9*p.H) (Nat.sub_le (levels p.H) 1)
  have hp := prepare_lower p
  have hs := ProfileScore.cost_le p
  simp only [cost,frontCost,requests,List.length_append,mul_add,mul_left_comm (levels p.H) 4 p.H,
    mul_left_comm (levels p.H) 9 p.H,mul_left_comm (levels p.H) 20 p.H] at *
  omega

theorem scalar_lower (L : List Request) : 7*L.length ≤ RadixList.cost L := by
  induction L with
  | nil => exact le_rfl
  | cons r L ih =>
    have hr : 7 ≤ r.cost := by cases r <;> simp only [Request.cost] <;> omega
    rw [List.length_cons,RadixList.cost,List.map_cons,List.sum_cons]
    unfold RadixList.cost at ih
    omega

theorem charge_le (p : Profile h b) :
    ProfileScore.cost p.H + charge p ≤ 14*(TicketSupply.supply p).time := by
  have hs := scalar_lower (requests p)
  have hc := control_le p
  have ht := (RadixList.specification (prepare p).val).time [] []
  have he : (RadixList.commands (prepare p).val []).val = requests p := by
    rw [← order,RadixList.build,Code.val_bind]
  rw [he] at ht
  rw [charge,TicketSupply.supply,Code.time_bind]
  omega

end DFVS.Flat.RowControl
