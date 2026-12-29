import LinkReply

/-!
# The complete linked initial split, including the pivot query

The flag in register 14 is zero on rejection, one on an acyclic
instance, and k+1 when k is positive and the first round is due.
The parent masks and the graph are in the actual final memory.
-/
namespace DFVS.Flat.LinkSplit
open Cslib.WordRAM
open Link (Segment)
open LinkPivot (Params)
open Induce (Marks)
open Slots (width Words GraphAt Keep)
open SplitStart (status ram)

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ}
  {q k : ℕ} {y z : Data 48}

def beginSplit := ((clear.seq LinkPivot.pivot).seq decode).seq finish

theorem good : beginSplit.Good :=
  ((clear_good.seq LinkPivot.good).seq decode_good).seq finish_good

theorem size : beginSplit.size = 466 := rfl

def cost (d : Indexed.Data V) (k : ℕ) :=
  2*(ram d.vs.length k (d.pivot Indexed.zero).val + Pivot.charge d +
    PivotReply.cost (d.pivot Indexed.zero).val)+140

theorem time_le (d : Indexed.Data V) (k : ℕ) :
    cost d k ≤ 244*d.vs.length+150*d.es.length+200 := by
  have := Pivot.charge_detail d
  unfold cost
  cases (d.pivot Indexed.zero).val <;> simp [ram,PivotReply.cost] <;> (try split_ifs) <;> omega

theorem cost_le (hd : d.Valid) (k : ℕ) : cost d k ≤ 36*(d.split k).time+140 := by
  have := SplitPivot.charge_le hd k
  unfold cost SplitPivot.charge at *
  omega

structure Result (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ) (q k : ℕ) : Prop where
  regs : Params z d q k
  flag : z.regs 14 = status k (d.pivot Indexed.zero).val
  ready : SplitStart.Ready z.mem q key d k (d.pivot Indexed.zero).val
  graph : GraphAt z.mem key d (8*q)
  words : Words (width q) z.mem
  keep : Keep y.mem z.mem (3*q) (Pivot.base q)
  high : ∀ i, Pivot.base q+13*q ≤ i → z.mem i = y.mem i

theorem execute (s : Params y d q k) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hk : k ≤ q) (hm : Words (width q) y.mem)
    (hg : GraphAt y.mem key d (8*q)) :
    ∃ z t, beginSplit.RunsTo (width q) y z t ∧ t ≤ cost d k ∧ Result y z d key q k := by
  obtain ⟨a,ra,ha⟩ := zero s hd hn hv hk hm hg
  obtain ⟨b,u,rb,le,regs,piv,v⟩ := LinkPivot.execute ha.regs hd hn hv ha.words ha.graph
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have lo := Pivot.low hq
  have hz : Marks b.mem key Indexed.zero 0 (8*q) := by
    refine ⟨ha.zero.below,?_⟩
    intro v
    exact (piv.frame _ (.inl ((ha.zero.below v).trans_le (by omega)))).trans (ha.zero.read v)
  obtain ⟨c,rc,hc⟩ := decoded regs.toParams hn hv hk piv.words v
  obtain ⟨z,t,rd,eq,h⟩ := resume hc hd hn hv hk piv.graph hz
  refine ⟨z,_,((ra.seq rb).seq rc).seq rd,?_,h.regs,h.flag,h.ready,h.graph,h.words,?_,?_⟩
  · unfold LinkPivot.cost at le
    unfold cost
    omega
  · intro i l r
    exact (h.frame i l).trans ((piv.frame i (.inl r)).trans (ha.frame i l))
  intro i hi
  exact (h.frame i (by omega)).trans ((piv.frame i (.inr hi)).trans (ha.frame i (by omega)))

theorem Result.protected (h : Result y z d key q k) (hq : 0 < q)
    (i : ℕ) (hi : 2^width q ≤ i) : z.mem i = y.mem i :=
  h.high i (le_trans (Pivot.room hq).le hi)

end DFVS.Flat.LinkSplit
