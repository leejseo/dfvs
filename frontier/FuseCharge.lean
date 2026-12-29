import FuseRows

/-! # Covering every branch and argument assignment in a scalar call -/
namespace DFVS.Flat.FuseStep
open Indexed (Code)
open RamTicket
open TicketSupply

variable {h b : ℕ} {p : Profile h b} {A : Type}

def Wide (u : Writer) := ∀ L, 4*(u L).val.length ≤ (u L).time + 4*L.length

theorem Wide.pair {f g : Writer} (a : Wide f) (b : Wide g) : Wide (pair f g) := by
  intro L
  rw [TicketSupply.pair,Code.time_bind,Code.val_bind]
  have := a (g L).val
  have := b L
  omega

theorem Wide.table {f : A → Writer} {k : Code (List A)} (hf : ∀ a, Wide (f a)) :
    Wide (table f k) := by
  have h : ∀ L : List A, Wide (cells f L) := by
    intro L
    induction L with
    | nil => intro L; exact Nat.le_add_left _ _
    | cons a L ih => exact (hf a).pair ih
  intro L
  rw [TicketSupply.table,Code.time_bind,Code.val_bind]
  have := h k.val L
  omega

theorem Wide.digit {a : Code ℕ} (ha : 1 ≤ a.time) : Wide (digit a) := by
  intro L
  simp only [TicketSupply.digit,Code.time_bind,Code.time_step,Code.time_ret,Code.val_bind,
    Code.val_step,Code.val_ret,List.length_cons]
  omega

theorem row_wide (d : RamTicket.Meta p) : Wide (row d) := by
  apply Wide.pair
  · apply Wide.table
    intro a
    apply Wide.digit
    rw [Meta.maskRadix,Code.time_bind]; omega
  apply Wide.pair
  · apply Wide.table
    intro j
    apply Wide.digit
    rw [Meta.cutRadix,Code.time_bind]; omega
  apply Wide.table
  intro i
  apply Wide.table
  intro a
  apply Wide.pair
  · apply Wide.digit
    rw [Meta.optionRadix]
    split
    · exact le_rfl
    rw [Code.time_bind]; omega
  apply Wide.table
  intro _
  apply Wide.digit
  rw [periodAt_time]; omega

theorem cost_le (p : Profile h b) :
    ProfileScore.cost p.H + cost p ≤ 14*(TicketSupply.supply p).time := by
  have hc := RowControl.control_le p
  have ht := (RadixList.specification (prepare p).val).time [] []
  have he : (RadixList.commands (prepare p).val []).val = RowControl.requests p :=
    by rw [← RowControl.order,RadixList.build,Code.val_bind]
  rw [he] at ht
  have hw := row_wide (prepare p).val []
  have hk : (RowControl.requests p).length = (TicketSupply.supply p).val.length := by
    rw [← RowControl.order,← List.length_map (f := RadixStep.Request.maximum),RadixList.value]
  rw [cost,RowControl.charge,TicketSupply.supply,Code.time_bind,Code.val_bind]
  rw [TicketSupply.supply,Code.val_bind] at hk
  rw [List.length_nil] at hw
  omega

end DFVS.Flat.FuseStep
