import Pivot
import PivotReply

/-! # The split prefix, pivot search, reply decoder and split suffix

The suspended split resumes at PC 5 on the memory left by both SCC
passes. The input of the decoder is the word returned by the arc scan.
Only the positive-budget rounds have an indexed charge.
-/
namespace DFVS.Flat.SplitPivot
open Cslib.WordRAM SplitStart
open Induce (Mem Marks)
open Slots (Keep Words GraphAt width)

variable {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ}
  {q k : ℕ} {d : Indexed.Data V} {M N : Mem}

def rounds (d : Indexed.Data V) (k : ℕ) :=
  match (d.pivot Indexed.zero).val with
  | none => 0
  | some v => if k = 0 then 0 else
      (d.rounds v k (k+1) (Indexed.single v) (Indexed.diff Indexed.one (Indexed.single v))).time

def charge (d : Indexed.Data V) (k : ℕ) :=
  ram d.vs.length k (d.pivot Indexed.zero).val + Pivot.charge d +
    PivotReply.cost (d.pivot Indexed.zero).val + rounds d k

theorem charge_le (hd : d.Valid) (k : ℕ) : charge d k ≤ 18*(d.split k).time := by
  rw [charge,indexed_time hd k,show residual d k = (d.pivot Indexed.zero).time + rounds d k from rfl]
  have h := Pivot.charge_sharp d
  have hu := PivotReply.cost_le (d.pivot Indexed.zero).val
  cases e : (d.pivot Indexed.zero).val with
  | none => rw [e] at hu; simp only [ram]; split <;> omega
  | some v =>
    rw [e] at hu
    simp only [ram]
    split <;> split <;> omega

structure Started (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (k : ℕ) : Prop where
  trace :
    let w := width q
    let o := (d.pivot Indexed.zero).val
    ∃ z P n y pc t,
      Run w 0 (entry M d q k) 5 z (5*d.vs.length+1) ∧
      Marks z.mem key Indexed.zero 0 (8*q) ∧
      Pivot.Computed q z.mem P key d ∧
      run w PivotScan.program (11*d.es.length+2)
        ⟨0,PivotScan.entry P d q (Pivot.base q+6*q)⟩ = some (n,PivotScan.cost d) ∧
      let s := {z with mem := P}
      (PivotReply.entry s n).Bounded w ∧
      Runs w PivotReply.program ⟨0,PivotReply.entry s n⟩
        ⟨4,(reply s key o).data⟩ (PivotReply.cost o-1) ∧
      step w PivotReply.program ⟨4,(reply s key o).data⟩ = .halt o.isSome.toNat ∧
      Run w 5 (reply s key o) pc y t ∧
      step w program ⟨pc,y.data⟩ = .halt (status k o) ∧
      y.mem = N ∧ (5*d.vs.length+1) + t + 1 = ram d.vs.length k o
  ready : Ready N q key d k (d.pivot Indexed.zero).val
  words : Words (width q) N
  keep : Keep M N (3*q) (Pivot.base q)
  graph : GraphAt N key d (8*q)

theorem execute (hm : Words (width q) M) (hd : d.Valid) (hn : Keys.Names key q)
    (hg : GraphAt M key d (8*q)) (hv : d.vol ≤ q) (hk : k ≤ q) :
    ∃ N, Started q M N key d k := by
  have hw : Store.width q ≤ width q := by unfold Store.width width; omega
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have low := Pivot.low hq
  let e := 8*q+2*d.vs.length
  let o := (d.pivot Indexed.zero).val
  obtain ⟨T,a,b,go,zero,graph,fr,he,hk'⟩ := prefixRun hd hn.inj hn.lt hv le_rfl hk hg hw
  let z : Bank := ⟨T,e,e,q,k,0,0,a,b,0⟩
  have hz : z.data.Bounded (width q) := go.bounded (entry_bounded M d hm hv le_rfl hk hw)
  obtain ⟨P,piv⟩ := Pivot.execute hd hn hv hz.2 graph
  let s := {z with mem := P}
  have hs : s.data.Bounded (width q) := ⟨hz.1,piv.words⟩
  have hz' : Marks P key Indexed.zero 0 (8*q) :=
    ⟨zero.below,fun v => (piv.frame _ (.inl ((zero.below v).trans_le (by omega)))).trans (zero.read v)⟩
  obtain ⟨y,pc,t,next,halt,eq,ready,away⟩ := SplitStart.finish (a := a) (b := b)
    hn.inj hn.lt hd rfl he hk' piv.graph hz' o
  have hf : Fits (width q) (PivotScan.encode key o) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,scan⟩ := piv.trace
    exact PivotReply.scanned_fits scan
  have decode := PivotReply.execute s key o hf
  have init := PivotReply.entry_bounded hs hf
  refine ⟨y.mem,⟨z,P,_,y,pc,t,go,zero,piv,run_mono piv.halt (PivotScan.cost_le d),
    init,decode,PivotReply.finish _ _ _,next,halt,rfl,eq⟩,ready,
    (next.bounded (decode.bounded init)).2,?_,?_⟩
  · intro u l r
    exact (away u l).trans ((piv.frame u (.inl r)).trans (fr u l))
  · exact Block.HoldsList.frame piv.graph (fun u l _ => away u (by omega))

end DFVS.Flat.SplitPivot
