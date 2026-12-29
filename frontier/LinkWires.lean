import LinkMasks

/-!
# Linking the node and wire scans

Register 24 receives the end of the node diagonal. Register 25 is the
return word of the vertex-wire scan and then of the arc-wire scan.
No worker traverses an edge or vertex list to count its entries.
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

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W S T U I D : Mask V}
  {q k j : ℕ} {y z : Data 48} {N : Mem}

def nodeArgs : List (Arg 48) := [
  .const 0 1, .const 1 2, .copy 2 27, .copy 3 28, .copy 4 31, .copy 5 34,
  .const 6 0, .const 7 0]

def vertexArgs : List (Arg 48) := [
  .const 0 0, .const 1 1, .const 2 2, .copy 3 27, .bin .add 4 3 3, .bin .add 5 4 1,
  .bin .add 6 4 3, .bin .add 7 4 4, .bin .add 8 7 3, .bin .add 9 26 1,
  .copy 10 28, .copy 11 31, .copy 12 35, .const 13 0, .const 14 0,
  .const 15 0, .const 16 0, .const 17 0]

def arcArgs : List (Arg 48) := [
  .const 0 1,.copy 1 31,.copy 2 30,.copy 3 25,.copy 4 27,.copy 5 26,
  .const 6 0,.const 7 0,.const 8 0]

def node := Link.call (Layout.low (by decide : 7+2 ≤ 48)) nodeArgs NetNodes.program 0 24
def vertex := Link.call (Layout.low (by decide : 17+2 ≤ 48)) vertexArgs NetVertex.program 0 25
def arc := Link.call (Layout.low (by decide : 8+2 ≤ 48)) arcArgs NetArc.program 0 25
def emit := (node.seq vertex).seq arc

theorem good : emit.Good := by
  have n : node.Good := Link.call_good _ _ NetNodes.fixed.2 _ _
  have v : vertex.Good := Link.call_good _ _ NetVertex.fixed.2 _ _
  have a : arc.Good := Link.call_good _ _ NetArc.fixed.2 _ _
  exact (n.seq v).seq a

theorem size : emit.size = 243 := rfl

theorem node_run (s : Loc y d q k j) (hq : 0 < q)
    (h : NetNodes.Built (width q) q (base q) y.mem N key d) :
    ∃ z, node.RunsTo (width q) y z (10+2*NetNodes.cost d) ∧ Loc z d q k j ∧
      z.mem = N ∧ z.regs 24 = base q+4*d.vs.length+4 := by
  have hi := Pivot.room hq
  have ok : Arg.Safe (width q) y nodeArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,nodeArgs]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := NetNodes.entry y.mem q (base q) d
  have reg (r : Fin 7) :
      (Arg.eval y nodeArgs).regs ((Layout.low (by decide : 7+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,NetNodes.entry,NetNodes.pc,NetNodes.regs,Layout.low,
      Arg.eval,Arg.assign,Arg.value,Arg.dest,nodeArgs,Function.update,s.volume,s.diag,s.arcpos,s.base]
  have stop : step (width q) NetNodes.program (NetNodes.finish N q (base q) d) =
      .halt (base q+4*d.vs.length+4) := step_halt (s := NetNodes.finish N q (base q) d) (i := 5) rfl
  obtain ⟨z,run,val,mem,fr⟩ := Link.native (limit := 26) (by decide : 7+2 ≤ 48) (by decide)
    (by simp [nodeArgs,Arg.dest]) NetNodes.fixed.2.2 ok h.start reg rfl rfl h.trace stop 24
  rw [Link.ticks,show nodeArgs.length = 8 from rfl,show 8+2*(13*d.vs.length+11+1)+2 =
    10+2*NetNodes.cost d by unfold NetNodes.cost; omega] at run
  exact ⟨z,run,s.frame (by decide) fr,mem,val⟩

set_option maxHeartbeats 850000 in
theorem vertex_run (s : Loc y d q k j) (hq : 0 < q) (hk : k ≤ q)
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

theorem arc_run (s : Loc y d q k j) (hq : 0 < q)
    (ptr : y.regs 25 = wireBase q+12*d.vs.length)
    (h : NetArc.Written (width q) q (wireBase q+12*d.vs.length) y.mem N key d k) :
    ∃ z, arc.RunsTo (width q) y z (11+2*NetArc.cost d) ∧ Loc z d q k j ∧
      z.mem = N ∧ z.regs 24 = y.regs 24 ∧
      z.regs 25 = wireBase q+12*d.vs.length+3*d.es.length := by
  have hi := Pivot.room hq
  have ok : Arg.Safe (width q) y arcArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,arcArgs]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let c := wireBase q+12*d.vs.length
  let x := NetArc.entry y.mem q c d k
  have reg (r : Fin 8) :
      (Arg.eval y arcArgs).regs ((Layout.low (by decide : 8+2 ≤ 48)).reg r) = x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,c,NetArc.entry,NetArc.Bank.data,NetArc.first,
      NetArc.limit,Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,arcArgs,Function.update,
      s.volume,s.endpos,s.arcpos,s.budget,ptr]
  obtain ⟨a,b,go⟩ := h.trace
  let t := NetArc.finish N q c d k a b
  have stop : step (width q) NetArc.program ⟨14,t.data⟩ = .halt (c+3*d.es.length) :=
    step_halt (s := ⟨14,t.data⟩) (i := 3) rfl
  obtain ⟨z,run,val,mem,fr⟩ := Link.native (limit := 24) (by decide : 8+2 ≤ 48) (by decide)
    (by simp [arcArgs,Arg.dest]) NetArc.fixed.2.2 ok h.start reg rfl rfl go stop 25
  rw [Link.ticks,show arcArgs.length = 9 from rfl,show 9+2*(13*d.es.length+2+1)+2 =
    11+2*NetArc.cost d by unfold NetArc.cost; omega] at run
  exact ⟨z,run,s.frame (r := 25) (by decide) (fun i hi => fr i (by omega)),mem,
    fr 24 (by decide) (by decide),val⟩

end DFVS.Flat.LinkWires
