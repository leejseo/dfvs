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

structure Attempt (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) (r : Branch h b)
    (M N : Mem) : Prop where
  trace : ∃ B A P, WalkState.Started q M B key d W ∧
    WalkRun.Trace q key d B A (Indexed.zero,W) (WalkCalls.ticket d W r).requests
      (d.run (prepare r.1).val W r.2).val ∧
    WalkState.Moved q A P key d (d.proposal W r) (20*q) 0 ∧
    CheckSet.Tested q 0 (14*q) b P N key d (d.proposal W r) W
  ready : Ready q key d W N
  result : Reply N key (d.visit W none r).val 0

set_option maxHeartbeats 800000 in
theorem attempt (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hb : b ≤ q)
    (hh : h ≤ q) (hs : (d.card W).val = h) (hm : Ready q key d W M) (r : Branch h b) :
    ∃ N, Attempt q key d W r M N := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hqq : q ≤ q*q := Nat.le_mul_of_pos_left _ hq
  obtain ⟨B,start⟩ := WalkState.start hd hn hv hm.words hm.graph hm.forbidden
  obtain ⟨A,go,finished⟩ := WalkRun.execute ⟨hd,hn,hv,start.words,start.graph⟩ hh hb hs
    start.saved start.state .root (WalkCalls.ticket d W r).flow
  have saved := start.saved.frame hn.lt (finished.keep.sub le_rfl (by omega))
  obtain ⟨P,z⟩ := WalkState.finish hd hn hv finished.output.hm finished.output.hg finished.state
  have hw := saved.frame hn.lt (z.frame.keep (.inr (by omega)))
  have room := Slots.room hq (i := 1) (by omega)
  unfold Slots.stride at room
  obtain ⟨N,t⟩ := CheckSet.execute hd hn hv hb z.words z.graph z.result hw (by omega)
    (room.of_le (by omega))
  refine ⟨N,⟨B,A,P,start,go,z,t⟩,⟨t.words,t.graph,hw.frame hn.lt (t.high.sub le_rfl (by omega))⟩,?_⟩
  simp only [Indexed.Data.visit,Code.val_bind]
  rw [CheckSet.agrees]
  split
  · rintro _ eq
    cases eq
    exact z.result.frame hn.lt (t.low.sub le_rfl (by omega))
  · intro _ eq; cases eq

inductive Trace (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) :
    Mem → Mem → Option (Mask V) → List (Branch h b) → ℕ → Prop where
  | done (M : Mem) (a : Option (Mask V)) : Trace q key d W M M a [] 0
  | skip {M N : Mem} {r : Branch h b} {rs : List (Branch h b)} {X : Mask V} {t : ℕ}
      (tail : Trace q key d W M N (some X) rs t) :
      Trace q key d W M N (some X) (r::rs) (1+t)
  | test {M P N : Mem} {r : Branch h b} {rs : List (Branch h b)} {t : ℕ}
      (step : Attempt q key d W r M P)
      (tail : Trace q key d W P N (d.visit W none r).val rs t) :
      Trace q key d W M N none (r::rs) (fee d W none r+t)

theorem loop (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hb : b ≤ q)
    (hh : h ≤ q) (hs : (d.card W).val = h) (hm : Ready q key d W M) (rs : List (Branch h b)) (a : Option (Mask V))
    (ha : Reply M key a 0) :
    ∃ N, Trace q key d W M N a rs (bill d W a rs) ∧ Ready q key d W N ∧
      Reply N key (rs.foldl (fun z r => (d.visit W z r).val) a) 0 := by
  induction rs generalizing M a with
  | nil => exact ⟨M,.done M a,hm,ha⟩
  | cons r rs ih =>
    rw [bill,List.foldl_cons]
    cases a with
    | some X =>
      obtain ⟨N,t,s,y⟩ := ih hm (some X) ha
      exact ⟨N,.skip t,s,y⟩
    | none =>
      obtain ⟨P,p⟩ := attempt hd hn hv hb hh hs hm r
      obtain ⟨N,t,s,y⟩ := ih p.ready _ p.result
      exact ⟨N,.test p t,s,y⟩

structure Computed (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) (b : ℕ)
    (M N : Mem) : Prop where
  trace : let L := schedule (d.card W).val b
          Trace q key d W M N none L (bill d W none L)
  ready : Ready q key d W N
  result : Reply N key (d.disjoint W b).val 0

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hb : b ≤ q)
    (hm : Ready q key d W M) : ∃ N, Computed q key d W b M N := by
  have hh : (d.card W).val ≤ q := by
    rw [Indexed.Data.val_card]
    exact (List.length_filter_le _ _).trans (by unfold Indexed.Data.vol at hv; omega)
  obtain ⟨N,t,s,y⟩ := loop hd hn hv hb hh rfl hm (schedule (d.card W).val b) none (by intro _ e; cases e)
  refine ⟨N,t,s,?_⟩
  simp only [Indexed.Data.disjoint,Code.val_bind,RamTicket.program_val]
  exact y

end DFVS.Flat.TicketSearch
