import WalkCalls
import GatePool
import Pool

/-! # Running all graph queries from a ticket in order -/
namespace DFVS.Flat.WalkRun
open WalkCalls (Request call total ticket)
open Slots (BankAt GraphAt Keep Words width stride)
open Induce (Mem)
open Indexed (Mask)
open RamTicket (prepare)

variable {V : Type} [DecidableEq V] [Fintype V] {h b q : ℕ} {d : Indexed.Data V}
  {key : V → ℕ} {M N : Mem}

def price (d : Indexed.Data V) : Request V h b → ℕ
  | .cut W C S U k j _ => Pool.charge d W C S U k j
  | .gate W C S T D s j => GatePool.charge d W C S T h b D s j

theorem price_le (hd : d.Valid) (u : Request V h b) : price d u ≤ 30*(call d u).time := by
  cases u with
  | cut W C S U k j _ => exact Pool.charge_le hd W C S U k j
  | gate W C S T D s j => exact GatePool.charge_le hd W C S T h b D s j

theorem total_le (hd : d.Valid) (L : List (Request V h b)) :
    total (price d) L ≤ 30*total (fun u => (call d u).time) L := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons u us ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (price_le hd u) ih

def charge (d : Indexed.Data V) (W : Mask V) (r : Branch h b) :=
  let L := (ticket d W r).requests
  (d.run (prepare r.1).val W r.2).time - total (fun u => (call d u).time) L +
    total (price d) L

theorem charge_le (hd : d.Valid) (W : Mask V) (r : Branch h b) :
    charge d W r ≤ 30*(d.run (prepare r.1).val W r.2).time := by
  have := (ticket d W r).paid
  have := total_le hd (ticket d W r).requests
  simp only [charge]
  omega

def Ran (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (M N : Mem) :
    Request V h b → Prop
  | .cut W C S U k j _ => Pool.Computed q M N key d W C S U k j
  | .gate W C S T D s j => GatePool.Computed q M N key d W C S T h b D s j

structure Finished (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (M N : Mem) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  keep : Keep M N (stride q) (42*(q*q))

theorem step (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hh : h ≤ q) (hb : b ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (u : Request V h b) :
    ∃ N, Ran q key d M N u ∧ Finished q key d M N ∧ BankAt N key (call d u).val 0 := by
  cases u with
  | cut W C S U k j small =>
    obtain ⟨N,t⟩ := Pool.execute hd hn hv (small.trans hb) hm hg W C S U j
    exact ⟨N,t,⟨t.words,t.graph,t.keep⟩,t.result⟩
  | gate W C S T D s j =>
    obtain ⟨N,t⟩ := GatePool.execute hd hn hv hh hb hm hg W C S T D s j
    exact ⟨N,t,⟨t.words,t.graph,t.keep⟩,t.result⟩

inductive Trace (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) :
    Mem → Mem → List (Request V h b) → Prop where
  | nil (M : Mem) : Trace q key d M M []
  | cons {M P N : Mem} {u : Request V h b} {L : List (Request V h b)}
      (head : Ran q key d M P u) (reply : BankAt P key (call d u).val 0)
      (tail : Trace q key d P N L) : Trace q key d M N (u :: L)

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hh : h ≤ q) (hb : b ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (L : List (Request V h b)) :
    ∃ N, Trace q key d M N L ∧ Finished q key d M N := by
  induction L generalizing M with
  | nil => exact ⟨M,.nil _,hm,hg,.refl _ _ _⟩
  | cons u us ih =>
    obtain ⟨P,t,c,v⟩ := step hd hn hv hh hb hm hg u
    obtain ⟨N,r,z⟩ := ih c.words c.graph
    exact ⟨N,.cons t v r,z.words,z.graph,c.keep.trans z.keep⟩

end DFVS.Flat.WalkRun
