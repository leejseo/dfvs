import LinkTables
import CutFeed

/-! # Replaying the three network scans of a resident cut query -/
namespace DFVS.Flat.LinkPath
open LinkWires
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (BankAt Words width GraphAt)
open Indexed (Mask zero one diff)
open LinkBanks (Loc StateAt)
open Pivot (base)
open NetBuild (wireBase)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W S T U I D : Mask V}
  {q k j : ℕ} {y z : Data 48} {N : Mem}

set_option maxHeartbeats 850000 in
theorem vertexWide (s : Loc y d q k j) (hq : 0 < q) (hk : k ≤ 2*q)
    (h : NetVertex.Written (width q) q (wireBase q) y.mem N key d W S T U k I D) :
    ∃ z, vertex.RunsTo (width q) y z (20+2*NetVertex.cost d) ∧ Loc z d q k j ∧
      z.mem = N ∧ z.regs 24 = y.regs 24 ∧ z.regs 25 = wireBase q+12*d.vs.length := by
  have hi := Pivot.room hq
  have ok : Arg.Safe (width q) y vertexArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,vertexArgs,Function.update,s.volume,s.budget]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := NetVertex.entry y.mem q (wireBase q) k d
  have reg (r : Fin 17) :
      (Arg.eval y vertexArgs).regs ((Layout.low (by decide : 17+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,NetVertex.entry,NetVertex.Bank.data,Layout.low,
      Arg.eval,Arg.assign,Arg.value,Arg.dest,vertexArgs,Function.update,s.volume,s.diag,s.arcpos,
      s.wire,s.budget] <;> omega
  obtain ⟨u,a,b,c,go⟩ := h.trace
  let e := 8*q+2*d.vs.length
  let t := NetVertex.Bank.data ⟨N,q,k,e,e,wireBase q+12*d.vs.length,u,a,b,c⟩
  have stop : step (width q) NetVertex.program ⟨61,t⟩ = .halt (wireBase q+12*d.vs.length) :=
    step_halt (s := ⟨61,t⟩) (i := 12) rfl
  obtain ⟨z,run,val,mem,fr⟩ := Link.native (limit := 24) (by decide : 17+2 ≤ 48) (by decide)
    (by simp [vertexArgs,Arg.dest]) NetVertex.fixed.2.2 ok h.initial reg rfl rfl go stop 25
  rw [Link.ticks,show vertexArgs.length = 18 from rfl,show 18+2*(51*d.vs.length+1+1)+2 =
    20+2*NetVertex.cost d by unfold NetVertex.cost; omega] at run
  exact ⟨z,run,s.frame (r := 25) (by decide) (fun i hi => fr i (by omega)),mem,
    fr 24 (by decide) (by decide),val⟩


theorem emit [Fintype V] (s : Loc y d q k j) (hv : d.vol ≤ q) (hk : k ≤ 2*q)
    {X Y : Mem} (x : NetNodes.Built (width q) q (base q) y.mem X key d)
    (u : NetVertex.Written (width q) q (wireBase q) X Y key d W S T U k I D)
    (v : NetArc.Written (width q) q (wireBase q+12*d.vs.length) Y N key d k) :
    ∃ z, LinkWires.emit.RunsTo (width q) y z (time d) ∧
      z.mem = N ∧ Built y z d key q k j W S T U I D := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have low := Pivot.low hq
  have small := hv
  unfold Indexed.Data.vol at small
  obtain ⟨a,r1,s1,hx,p1⟩ := node_run s hq x
  subst X
  obtain ⟨b,r2,s2,hy,p2,f2⟩ := vertexWide s1 hq hk u
  subst Y
  obtain ⟨z,r3,s3,hz,p3,f3⟩ := arc_run s2 hq f2 v
  subst N
  have run := (r1.seq r2).seq r3
  rw [show 10+2*NetNodes.cost d+(20+2*NetVertex.cost d)+(11+2*NetArc.cost d) =
    time d by unfold NetNodes.cost NetVertex.cost NetArc.cost time; omega] at run
  refine ⟨z,run,rfl,⟨s3,v.words,v.graph⟩,?_,?_,?_,?_,?_⟩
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

end DFVS.Flat.LinkPath
