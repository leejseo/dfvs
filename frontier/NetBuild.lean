import NetLayout
import NetMasks
import NetArc
import NetVertex
import Pivot

/-! # The split network in the recursive data memory -/
namespace DFVS.Flat.NetBuild
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words GraphAt width Keep stride)
open Indexed (Mask)
open private vertexWires arcWire from DFVS.RamNetBase

variable {V : Type} {q p : ℕ} {M N : Mem} {a : V → ℕ} {d : Indexed.Data V}

def wireBase (q : ℕ) := Pivot.base q+4*q

def cost (d : Indexed.Data V) :=
  NetMasks.cost d + NetNodes.cost d + NetVertex.cost d + NetArc.cost d

theorem cost_le (d : Indexed.Data V) : cost d ≤ 136*d.vol := by
  have := NetMasks.cost_le d
  have := NetNodes.cost_le d
  have := NetVertex.cost_le d
  have := NetArc.cost_le d
  unfold cost
  omega

variable [Fintype V]

theorem order (d : Indexed.Data V) (q : ℕ) (a : V → ℕ) (W S T U : Mask V)
    (p : ℕ) (I D : Mask V) :
    NetLayout.stream d q a W S T U p I D =
      d.vs.flatMap (NetVertex.records q a W S T U p I D) ++ d.es.flatMap (NetArc.records q a p) := by
  apply NetLayout.ordered
  · intro x
    simp only [vertexWires,List.flatMap_cons,List.flatMap_nil,NetLayout.record,
      Indexed.Data.net,Indexed.Data.wireAt,NetNodes.key_source,NetNodes.key_orig,
      NetNodes.key_gate,NetNodes.key_sink,NetVertex.records,List.cons_append,
      List.nil_append]
    split_ifs <;> rfl
  · intro x h
    rfl

structure Built (q : ℕ) (M N : Mem) (a : V → ℕ) (d : Indexed.Data V)
    (W S T U : Mask V) (p : ℕ) (I D : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N a d (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  nodes : Block.HoldsList (Pivot.base q) (Induce.words (NetNodes.key q a)
    (Induce.diag d.nodes.val)) N
  wires : Block.HoldsList (wireBase q) (NetLayout.stream d q a W S T U p I D) N
  trace : ∃ X Y Z, NetMasks.Built q M X a d W S T U I D ∧
    NetNodes.Built (width q) q (Pivot.base q) X Y a d ∧
    NetVertex.Written (width q) q (wireBase q) Y Z a d W S T U p I D ∧
    NetArc.Written (width q) q (wireBase q+12*d.vs.length) Z N a d p

theorem executeWide (hd : d.Valid) (hn : Keys.Names a q) (hv : d.vol ≤ q) (hp : p ≤ 2*q)
    (hm : Words (width q) M) (hg : GraphAt M a d (8*q)) (W S T U I D : Mask V) :
    ∃ N, Built q M N a d W S T U p I D := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have low := Pivot.low hq
  have high : Fits (width q) (wireBase q+12*q) :=
    (NetMasks.room hq).of_le (by unfold wireBase Pivot.base; omega)
  have bound : 14*q ≤ wireBase q := by unfold wireBase; omega
  have small := hv
  unfold Indexed.Data.vol at small
  obtain ⟨X,x⟩ := NetMasks.execute hd hn hv hm hg W S T U I D
  obtain ⟨Y,y⟩ := NetNodes.execute hd hn hv x.words x.graph low
    (high.of_le (by unfold wireBase; omega))
  obtain ⟨Z,z⟩ := NetVertex.executeWide hd hn hv y.words y.graph
    (x.w.frame hn.lt (y.frame.keep (.inl (by omega))))
    (x.s.frame hn.lt (y.frame.keep (.inl (by omega))))
    (x.t.frame hn.lt (y.frame.keep (.inl (by omega))))
    (x.u.frame hn.lt (y.frame.keep (.inl (by omega)))) hp
    (x.i.frame hn.lt (y.frame.keep (.inl (by omega))))
    (x.dropped.frame hn.lt (y.frame.keep (.inl (by omega)))) bound high
  have ge : 8*q+(Induce.pack a d).length ≤ wireBase q := by
    have := Slots.length_le a d
    omega
  have gz : GraphAt Z a d (8*q) :=
    Block.HoldsList.frame y.graph (fun i _ h => z.frame i (.inl (by omega)))
  obtain ⟨N,n⟩ := NetArc.executeWide hd hn hv hp z.words gz (by omega :
    14*q ≤ wireBase q+12*d.vs.length) (high.of_le (by omega))
  refine ⟨N,n.words,n.graph,?_,?_,?_,X,Y,Z,x,y,z,n⟩
  · have h : 42*(q*q) ≤ Pivot.base q := by unfold Pivot.base; omega
    have h' : 42*(q*q) ≤ wireBase q := by unfold wireBase; omega
    exact (x.frame.keep (.inr (by unfold stride; omega))).trans
      ((y.frame.keep (.inl h)).trans ((z.frame.keep (.inl h')).trans
        (n.frame.keep (.inl (by omega)))))
  · apply y.nodes.frame
    intro i _ hi
    rw [NetNodes.length] at hi
    have hh : i < wireBase q := by unfold wireBase; omega
    exact (n.frame i (.inl (by omega))).trans (z.frame i (.inl hh))
  · rw [order,Block.holdsList_append_iff,NetVertex.length_records]
    refine ⟨?_,n.records⟩
    apply z.output.frame
    intro i _ hi
    rw [NetVertex.length_records] at hi
    exact n.frame i (.inl hi)

theorem execute (hd : d.Valid) (hn : Keys.Names a q) (hv : d.vol ≤ q) (hp : p ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M a d (8*q)) (W S T U I D : Mask V) :
    ∃ N, Built q M N a d W S T U p I D :=
  executeWide hd hn hv (by omega) hm hg W S T U I D

variable [DecidableEq V]

theorem paid (d : Indexed.Data V) (W S T U : Mask V) (p : ℕ) (I D : Mask V) :
    cost d ≤ 20*(d.flowTables W S T U p I D).time := by
  have := NetLayout.budget d W S T U p I D
  have := cost_le d
  omega

end DFVS.Flat.NetBuild
