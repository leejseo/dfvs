import GateSelect

/-!
# A candidate at a prescribed position in the stream

The guard is checked before installation. All accepted paths and
unsuccessful trials on all tested subsets share one isolated graph.
The selector writes its own accumulator. On rejection clear the result.
-/
namespace DFVS.Flat.GatePool
open Cslib.WordRAM
open Slots (Keep GraphAt BankAt Words width stride)
open Indexed (Mask Code zero diff)
open Induce (Mem)
open CutPath (Meter Paid)

variable {V : Type} [DecidableEq V] [Fintype V] {d : Indexed.Data V} {key : V → ℕ}
  {M N : Mem} {W C S T : Mask V} {q h b D s j : ℕ}

def selected (r : Indexed.Data V) (W S T : Mask V) (p s j : ℕ) :=
  ((r.seq T).foldl (fun z B => (GateFilter.choose r W S T p s z B).val) (j+1,zero)).2

def output (d : Indexed.Data V) (W C S T : Mask V) (h b D s j : ℕ) :=
  if (d.card T).val ≤ h ∧ D+s ≤ h+b then
    selected (d.isolate C).val W (diff S C) T (D+s) s j
  else zero

theorem value (hd : d.Valid) (W C S T : Mask V) (h b D s j : ℕ) :
    (d.traceChoice W C S T h b D s j).val = output d W C S T h b D s j := by
  rw [Indexed.Data.traceChoice,Code.val_bind,output]
  split
  · rw [Code.val_bind,GateFilter.select_eq (hd.isolate C)]
    rfl
  · rfl

structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W C S T : Mask V) (h b D s j : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  result : BankAt N key (d.traceChoice W C S T h b D s j).val 0
  trace : ∃ P, GateWitness.Counted q M P key d T ∧
    (if (d.card T).val ≤ h ∧ D+s ≤ h+b then
      let r := (d.isolate C).val
      ∃ X Y, CutStage.Opened q P X key d C ∧
        GateMachine.Computed q X Y key r W (diff S C) T (D+s) s j ∧
        CutStage.Closed q Y N key d
    else Pool.Finish q P N key d none)

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hh : h ≤ q) (hb : b ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (W C S T : Mask V) (D s j : ℕ) :
    ∃ N, Computed q M N key d W C S T h b D s j := by
  obtain ⟨P,t⟩ := GateWitness.count hd hn hv hm hg T
  by_cases e : (d.card T).val ≤ h ∧ D+s ≤ h+b
  · obtain ⟨X,x⟩ := CutStage.install hd hn hv t.words t.graph C
    have hp : D+s ≤ 2*q := by omega
    obtain ⟨Y,y⟩ := GateMachine.execute (hd.isolate C) hn ((d.isolate_vol C).trans hv)
      hp (s := s) (by omega) x.words x.graph W (diff S C) T j
    obtain ⟨N,n⟩ := CutStage.close hv y.words y.graph (y.frame.arcs hv x.saved)
    refine ⟨N,n.words,n.graph,((t.stable.keep.trans x.keep).trans y.frame.keep).trans n.keep,
      ?_,P,t,by rw [if_pos e]; exact ⟨X,Y,x,y,n⟩⟩
    rw [Indexed.Data.traceChoice,Code.val_bind,if_pos e,Code.val_bind]
    exact y.result.frame hn.lt (n.front.sub le_rfl (by omega))
  · obtain ⟨N,n⟩ := Pool.finish hd hn hv t.words t.graph none (by simp)
    refine ⟨N,n.words,n.graph,t.stable.keep.trans n.stable.keep,?_,P,t,by rw [if_neg e]; exact n⟩
    rw [Indexed.Data.traceChoice,Code.val_bind,if_neg e,Code.val_pure]
    exact n.result

theorem Computed.read (e : Computed q M N key d W C S T h b D s j) :
    (fun v => decide (N (key v) = 1)) = (d.traceChoice W C S T h b D s j).val := by
  funext v
  have a : N (key v) = ((d.traceChoice W C S T h b D s j).val v).toNat := e.result v
  rw [a]
  cases (d.traceChoice W C S T h b D s j).val v <;> rfl

theorem coverage (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hh : h ≤ q) (hb : b ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (W C S T : Mask V)
    (ht : (Indexed.read T).card ≤ h) (hp : D+s ≤ h+b) (hs : s ≠ 0) {B : Finset V}
    (hc : B ∈ candidate d.rel (Indexed.read W) (Indexed.read C) (Indexed.read S)
      (Indexed.read T) D s) :
    ∃ j : Fin (cap D s), ∃ N, Computed q M N key d W C S T h b D s j.val ∧
      Indexed.read (fun v => decide (N (key v) = 1)) = B := by
  obtain ⟨j,hj⟩ := hd.trace_exists W C S T ht hp hs hc
  obtain ⟨N,e⟩ := execute hd hn hv hh hb hm hg W C S T D s j.val
  exact ⟨j,N,e,e.read ▸ hj⟩

def meter (d : Indexed.Data V) (W C S T : Mask V) (h b D s j : ℕ) : Meter :=
  let z := (GateWitness.countMeter d T).add ⟨0,0,3*d.vs.length⟩
  if (d.card T).val ≤ h ∧ D+s ≤ h+b then
    let r := (d.isolate C).val
    let iso : Meter := ⟨0,(d.isolate C).time,CutStage.cost d C+3*d.vs.length⟩
    (z.add iso).add ⟨(GateFilter.allMeter r W (diff S C) T (D+s) s (r.seq T)).query,
      (r.select T (r.test W (diff S C) T (D+s) s) j).time,
      GateMachine.cost r W (diff S C) T (D+s) s j⟩
  else z.add (Pool.finishMeter d none)

def charge (d : Indexed.Data V) (W C S T : Mask V) (h b D s j : ℕ) :=
  (meter d W C S T h b D s j).charge (d.traceChoice W C S T h b D s j).time

theorem paid (hd : d.Valid) (W C S T : Mask V) (h b D s j : ℕ) :
    Paid (meter d W C S T h b D s j) (d.traceChoice W C S T h b D s j).time 0 := by
  obtain ⟨cq,cl,cr⟩ := GateWitness.count_paid d T
  rw [Publish.cost] at cr
  have iso := CutStage.paid d C
  rw [meter,Indexed.Data.traceChoice,Code.time_bind]
  split
  · rw [Code.time_bind]
    obtain ⟨sq,sl,sr⟩ := GateFilter.paid (hd.isolate C) W (diff S C) T (D+s) s j
    have bill := GateMachine.cost_le (d.isolate C).val W (diff S C) T (D+s) s j
    constructor <;> simp only [Meter.add] <;> omega
  · constructor <;> simp only [Meter.add,Pool.finishMeter,GateWitness.countMeter,Indexed.Data.time_card,
      Publish.cost,SccReset.cost,CheckMask.cost] <;> omega

theorem charge_le (hd : d.Valid) (W C S T : Mask V) (h b D s j : ℕ) :
    charge d W C S T h b D s j ≤ 30*(d.traceChoice W C S T h b D s j).time :=
  (paid hd W C S T h b D s j).charge

end DFVS.Flat.GatePool
