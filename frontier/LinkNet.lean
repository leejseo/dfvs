import LinkWires
import NetFlow

/-!
# A linked network constructor with resident masks

The diagonal and triple arrays are the concrete input to the flow
program. The two end pointers are actual return words. This construction
works for all six resident masks, independently of how they were obtained.
-/
namespace DFVS.Flat.LinkWires
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (BankAt Words width GraphAt)
open Indexed (Mask zero one diff)
open LinkBanks (Loc StateAt)
open Pivot (base)
open NetBuild (wireBase)
open Induce (Mem)

variable {V : Type} [Fintype V] {d : Indexed.Data V} {key : V → ℕ} {W S T U I D : Mask V}
  {q k j : ℕ} {y z : Data 48} {N : Mem}

structure Built (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (W S T U I D : Mask V) : Prop where
  out : StateAt z d key q k j
  frame : Slots.WritesIn y.mem z.mem (base q) (base q+16*q)
  nodes : NetFlow.diag q key d z.mem
  wires : NetFlow.trip q key d (d.net W S T U k I D) z.mem
  nodeEnd : z.regs 24 = base q + 2*d.nodes.val.length
  wireEnd : z.regs 25 = wireBase q + 3*d.wires.val.length

def time (d : Indexed.Data V) := 128*d.vs.length+26*d.es.length+75

theorem execute (s : StateAt y d key q k j) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hk : k ≤ q)
    (hw : BankAt y.mem key W 0) (hs : BankAt y.mem key S q)
    (ht : BankAt y.mem key T (2*q)) (hu : BankAt y.mem key U (3*q))
    (hi : BankAt y.mem key I (4*q)) (hd' : BankAt y.mem key D (5*q)) :
    ∃ z, emit.RunsTo (width q) y z (time d) ∧ Built y z d key q k j W S T U I D := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have low := Pivot.low hq
  have high : Fits (width q) (wireBase q+12*q) :=
    (NetMasks.room hq).of_le (by unfold wireBase base; omega)
  have bound : 14*q ≤ wireBase q := by unfold wireBase; omega
  have small := hv
  unfold Indexed.Data.vol at small
  obtain ⟨X,x⟩ := NetNodes.execute hd hn hv s.words s.graph low
    (high.of_le (by unfold wireBase; omega))
  obtain ⟨a,r1,s1,hx,p1⟩ := node_run s.toLoc hq x
  subst X
  obtain ⟨Y,u⟩ := NetVertex.execute hd hn hv x.words x.graph
    (hw.frame hn.lt (x.frame.keep (.inl (by omega))))
    (hs.frame hn.lt (x.frame.keep (.inl (by omega))))
    (ht.frame hn.lt (x.frame.keep (.inl (by omega))))
    (hu.frame hn.lt (x.frame.keep (.inl (by omega)))) hk
    (hi.frame hn.lt (x.frame.keep (.inl (by omega))))
    (hd'.frame hn.lt (x.frame.keep (.inl (by omega)))) bound high
  obtain ⟨b,r2,s2,hy,p2,f2⟩ := vertex_run s1 hq hk u
  subst Y
  obtain ⟨Z,v⟩ := NetArc.execute hd hn hv hk u.words u.graph (by omega :
    14*q ≤ wireBase q+12*d.vs.length) (high.of_le (by omega))
  obtain ⟨z,r3,s3,hz,p3,f3⟩ := arc_run s2 hq f2 v
  subst Z
  have run := (r1.seq r2).seq r3
  rw [show 10+2*NetNodes.cost d+(20+2*NetVertex.cost d)+(11+2*NetArc.cost d) =
    time d by unfold NetNodes.cost NetVertex.cost NetArc.cost time; omega] at run
  refine ⟨z,run,⟨s3,v.words,v.graph⟩,?_,?_,?_,?_,?_⟩
  · have eq : wireBase q = base q+4*q := rfl
    intro i hh
    exact (v.frame i (by omega)).trans ((u.frame i (by omega)).trans (x.frame i (by omega)))
  · apply x.nodes.frame
    intro i _ hi
    rw [NetNodes.length] at hi
    have hh : i < wireBase q := by unfold wireBase; omega
    exact (v.frame i (.inl (by omega))).trans (u.frame i (.inl hh))
  · change Block.HoldsList (wireBase q) (NetLayout.stream d q key W S T U k I D) z.mem
    rw [NetBuild.order,Block.holdsList_append_iff,NetVertex.length_records]
    refine ⟨?_,v.records⟩
    apply u.output.frame
    intro i _ hi
    rw [NetVertex.length_records] at hi
    exact v.frame i (.inl hi)
  · rw [p3,p2,p1,Indexed.Data.nodes_length]
    omega
  rw [f3,Indexed.Data.wires_length]
  omega

end DFVS.Flat.LinkWires
