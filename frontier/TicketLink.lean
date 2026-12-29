import TicketLoop
import TicketSearch

/-!
# Interleaving ticket counts and the proposal verifier

Both the worker memory and its optional result are passed between
visits. A success suppresses subsequent attempts, but the counter
still advances over all remaining tickets.
-/
namespace DFVS.Flat.TicketLink
open RamTicket Indexed
open Induce (Mem)
open Slots (Words)

variable {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {q b h t w i : ℕ}
  {d : Indexed.Data V} {W : Mask V} {M N P : Mem} {a : Option (Mask V)}
  {rs : List (Branch h b)}

abbrev Worker (V : Type) := Mem × Option (Mask V)

inductive Step (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) :
    Worker V → Branch h b → Worker V → Prop where
  | skip {M : Mem} {X : Mask V} {r : Branch h b} :
      Step q key d W (M,some X) r (M,some X)
  | test {M N : Mem} {r : Branch h b} (go : TicketSearch.Attempt q key d W r M N) :
      Step q key d W (M,none) r (N,(d.visit W none r).val)

theorem chain (tr : TicketSearch.Trace q key d W M N a rs t) :
    TicketLoop.Chain (Step q key d W) (M,a) rs
      (N,rs.foldl (fun z x => (d.visit W z x).val) a) := by
  induction tr with
  | done => exact .nil
  | skip _ ih => exact .cons .skip ih
  | test go _ ih => exact .cons (.test go) ih

theorem scheduled (tr : TicketSearch.Computed q key d W b M N) :
    TicketLoop.Chain (Step q key d W) (M,none) (schedule (d.card W).val b)
      (N,(d.disjoint W b).val) := by
  simp only [Indexed.Data.disjoint,Code.val_bind,program_val]
  exact chain tr.trace

/-- Place the private counter rows at any address satisfying the
two word bounds. The worker memories M and N are exactly those in tr. -/
theorem executeFrom (tr : TicketSearch.Computed q key d W b M N)
    (hw : wordBits (d.card W).val b ≤ w)
    (hf : Cslib.WordRAM.Fits w (TicketLoop.top i (d.card W).val)) (hm : Words w P) :
    ∃ Q, TicketLoop.Computed w i (Step (h := (d.card W).val) (b := b) q key d W)
      P Q (M,none) (N,(d.disjoint W b).val) :=
  TicketLoop.execute hw hf hm (scheduled tr)

/-- Counter memory can be reused between calls, with no clearing. -/
theorem extend (tr : TicketSearch.Computed q key d W b M N) (P : Mem)
    (hm : Words (TicketLoop.width (d.card W).val b) P) :
    ∃ Q, TicketLoop.Computed (TicketLoop.width (d.card W).val b) 0
      (Step (h := (d.card W).val) (b := b) q key d W) P Q (M,none)
      (N,(d.disjoint W b).val) :=
  executeFrom tr (Nat.le_add_right _ _) (TicketLoop.room _ _) hm

theorem execute (tr : TicketSearch.Computed q key d W b M N) :
    ∃ Q, TicketLoop.Computed (TicketLoop.width (d.card W).val b) 0
      (Step (h := (d.card W).val) (b := b) q key d W) (fun _ => 0) Q
      (M,none) (N,(d.disjoint W b).val) :=
  TicketLoop.start (scheduled tr)

/-- Include the two charged components in the indexed search bound.
The residual indexed time is retained in the charge. -/
theorem measured (hd : d.Valid) (tr : TicketSearch.Computed q key d W b M N) :
    let h := (d.card W).val
    (∃ Q, TicketLoop.Computed (TicketLoop.width h b) 0
      (Step (h := h) (b := b) q key d W) (fun _ => 0) Q (M,none) (N,(d.disjoint W b).val)) ∧
    TicketCredit.overhead h b + TicketSearch.bill d W none (schedule h b) ≤
      TicketSearch.charge d W b ∧
    TicketSearch.charge d W b ≤ 33*(d.disjoint W b).time := by
  refine ⟨execute tr,?_,TicketSearch.charge_le hd W b⟩
  simp only [TicketSearch.charge]
  omega

/-- The separate indexed pass that supplies all maxima consumes at most
the residual indexed time already retained in the search charge. -/
theorem total (hd : d.Valid) (W : Mask V) (b : ℕ) :
    let h := (d.card W).val
    TicketSupply.setup h b + TicketCredit.overhead h b +
      TicketSearch.bill d W none (schedule h b) ≤ TicketSearch.charge d W b ∧
    TicketSearch.charge d W b ≤ 33*(d.disjoint W b).time := by
  refine ⟨?_,TicketSearch.charge_le hd W b⟩
  have hp := TicketSupply.setup_paid (h := (d.card W).val) (b := b) (d.visit W) none
  simp only [TicketSearch.charge,Indexed.Data.disjoint,Code.time_bind]
  omega

end DFVS.Flat.TicketLink
