import LinkProjectFlow

/-! # Wiring a reachability request and reading the reached bank -/
namespace DFVS.Flat.LinkProject
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open Pivot (base)
open NetBuild (wireBase)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {S X R : Mask V}
  {q k j : ℕ} {y z : Data 48} {N : Mem}

def wireArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 27,.const 3 2,.bin .mul 3 3 27,.bin .add 4 3 1,
  .copy 5 28,.copy 6 31,.copy 7 30,.copy 8 35,.const 9 0,.const 10 0,.const 11 0,
  .const 12 0,.const 13 0]

def wires := Link.call (Layout.low (by decide : 13+2 ≤ 48)) wireArgs WalkBuild.program 0 25

theorem wires_good : wires.Good := Link.call_good _ _ WalkBuild.fixed.2 _ _

set_option maxHeartbeats 700000 in
theorem wire_run [Fintype V] (s : Loc y d q k j) (hq : 0 < q)
    (h : WalkBuild.Written (width q) q (wireBase q) y.mem N key d S X) :
    ∃ z, wires.RunsTo (width q) y z (17+2*WalkBuild.wireCost d) ∧ Loc z d q k j ∧
      z.mem = N ∧ z.regs 24 = y.regs 24 ∧
      z.regs 25 = wireBase q+12*d.vs.length+3*d.es.length := by
  have hi := NetMasks.room hq
  have ok : Arg.Safe (width q) y wireArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,wireArgs,Function.update,s.volume]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := WalkBuild.entry y.mem q (wireBase q) d
  have reg (r : Fin 13) :
      (Arg.eval y wireArgs).regs ((Layout.low (by decide : 13+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,WalkBuild.entry,WalkBuild.Bank.data,Layout.low,
      Arg.eval,Arg.assign,Arg.value,Arg.dest,wireArgs,Function.update,s.volume,s.diag,s.arcpos,s.endpos,s.wire]
  obtain ⟨v,go,mem,endp⟩ := h.trace
  have stop : step (width q) WalkBuild.program ⟨51,v.data⟩ = .halt v.j :=
    step_halt (s := ⟨51,v.data⟩) (i := 8) rfl
  obtain ⟨z,run,val,eq,fr⟩ := Link.native (limit := 24) (by decide : 13+2 ≤ 48) (by decide)
    (by simp [wireArgs,Arg.dest]) WalkBuild.fixed.2.2 ok h.initial reg rfl rfl go stop 25
  rw [Link.ticks,show wireArgs.length = 15 from rfl,
    show 15+2*(33*d.vs.length+18*d.es.length+2+1)+2 = 17+2*WalkBuild.wireCost d
      by unfold WalkBuild.wireCost; omega] at run
  exact ⟨z,run,s.frame (by decide) (fun i hi => fr i (by omega)),
    eq.trans mem,fr 24 (by decide) (by decide),val.trans endp⟩

def readArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.const 2 2,.copy 3 28,.copy 4 31,
  .const 5 20,.bin .mul 5 5 27,.bin .add 5 34 5,.const 6 0,.const 7 0,.const 8 0]

def read := Link.call (Layout.low (by decide : 8+2 ≤ 48)) readArgs WalkReach.program 0 0

theorem read_good : read.Good := Link.call_good _ _ WalkReach.fixed.2 _ _

theorem read_run (s : Loc y d q k j) (hq : 0 < q)
    (h : WalkReach.Stored (width q) q (base q+20*q) y.mem N key d R) :
    ∃ z, read.RunsTo (width q) y z (13+2*WalkReach.readCost d) ∧ Loc z d q k j ∧
      z.mem = N := by
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have ok : Arg.Safe (width q) y readArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,readArgs,Function.update,s.volume,s.base]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := WalkReach.entry y.mem q (base q+20*q) d
  have reg (r : Fin 8) :
      (Arg.eval y readArgs).regs ((Layout.low (by decide : 8+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,WalkReach.entry,WalkReach.bank,Layout.low,
      Arg.eval,Arg.assign,Arg.value,Arg.dest,readArgs,Function.update,s.volume,s.diag,s.arcpos,s.base]
  obtain ⟨v,go,mem⟩ := h.trace
  have stop := step_halt (s := ⟨10,v⟩) (i := 0) (w := width q) (p := WalkReach.program) rfl
  obtain ⟨z,run,_,eq,fr⟩ := Link.native (limit := 26) (by decide : 8+2 ≤ 48) (by decide)
    (by simp [readArgs,Arg.dest]) WalkReach.fixed.2.2 ok h.initial reg rfl rfl go stop 0
  rw [Link.ticks,show readArgs.length = 11 from rfl,show 11+2*(8*d.vs.length+1+1)+2 =
    13+2*WalkReach.readCost d by unfold WalkReach.readCost; omega] at run
  exact ⟨z,run,s.frame (by decide) fr,eq.trans mem⟩

end DFVS.Flat.LinkProject
