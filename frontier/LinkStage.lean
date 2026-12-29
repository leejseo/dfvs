import LinkAnswer

/-! # Linking the three copies and the isolation filter -/
namespace DFVS.Flat.LinkStage
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open Induce (Mem arcs)
open CutStage (moveCost stage start save)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {C : Mask V}
  {q k j a b i : ℕ} {y z : Data 48} {N : Mem}

def moveArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 20,.copy 3 21,.copy 4 22,.const 5 0,.const 6 0]

def move := Link.call (Layout.low (by decide : 6+2 ≤ 48)) moveArgs Copy.program 0 0

theorem move_good : move.Good := Link.call_good _ _ Copy.fixed.2 _ _

theorem move_run (hm : Words (width q) y.mem)
    (hf : Fits (width q) (14*q)) (hq : 0 < q)
    (hx : y.regs 20 = a) (hy : y.regs 21 = a+2*d.es.length) (hz : y.regs 22 = b)
    (ha : a+2*d.es.length ≤ 14*q) (hb : b ≤ 14*q)
    (c : Copy.Copied (width q) y.mem N a b (arcs key d)) :
    ∃ z, move.RunsTo (width q) y z (9+2*moveCost d) ∧
      z.mem = N ∧ Words (width q) N ∧ LinkFlow.Keeps y z := by
  have ok : Arg.Safe (width q) y moveArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,moveArgs]
    exact hf.of_le (by omega)
  let x := Copy.entry y.mem a b (2*d.es.length)
  have init : x.data.Bounded (width q) := by
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> apply hf.of_le <;> simp [x,Copy.entry,Copy.Bank.data] <;> omega
  have reg (r : Fin 6) :
      (Arg.eval y moveArgs).regs ((Layout.low (by decide : 6+2 ≤ 48)).reg r) = x.data.regs r := by
    fin_cases r <;> first | rfl | exact hx | exact hy | exact hz
  obtain ⟨u,g⟩ := c.trace
  rw [arcs,Induce.length_words] at g
  let e := 2*d.es.length
  let f : Copy.Bank := ⟨N,a+e,a+e,b+e,u⟩
  have stop : step (width q) Copy.program ⟨6,f.data⟩ = .halt (b+e) :=
    step_halt (s := ⟨6,f.data⟩) (i := 4) rfl
  obtain ⟨z,r,_,m,fr⟩ := Link.native (limit := 26) (by decide : 6+2 ≤ 48) (by decide)
    (by simp [moveArgs,Arg.dest]) Copy.fixed.2.2 ok init reg rfl rfl g stop 0
  rw [Link.ticks,show moveArgs.length = 7 from rfl,
    show 7+2*(6*(2*d.es.length)+1+1)+2 = 9+2*moveCost d by unfold moveCost; omega] at r
  exact ⟨z,r,m,(g.bounded init).2,fun i hi => fr i hi (by omega)⟩

def isoArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 31,.copy 3 30,.const 4 12,.bin .mul 4 4 27,
  .const 5 0,.const 6 0,.const 7 0,.const 8 0,.const 9 0,.const 10 0]

def filter := Link.call (Layout.low (by decide : 10+2 ≤ 48)) isoArgs GuessIsolate.program 0 24

theorem filter_good : filter.Good := Link.call_good _ _ GuessIsolate.fixed.2 _ _

theorem filter_run (s : Loc y d q k j) (hq : 0 < q)
    (c : GuessIsolate.Built (width q) q (start q d) (stage q) 0 y.mem N key d C) :
    ∃ z, filter.RunsTo (width q) y z (14+2*GuessIsolate.time d C) ∧ Loc z d q k j ∧
      z.mem = N ∧ z.regs 24 = stage q+2*(d.isolate C).val.es.length := by
  have hi := NetMasks.room hq
  have ok : Arg.Safe (width q) y isoArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,isoArgs,Function.update,s.volume]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := GuessIsolate.entry y.mem (start q d) (stage q) 0 d
  have reg (r : Fin 10) :
      (Arg.eval y isoArgs).regs ((Layout.low (by decide : 10+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,GuessIsolate.entry,GuessIsolate.Bank.data,
      Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,isoArgs,Function.update,
      s.volume,s.arcpos,s.endpos,stage,start]
  obtain ⟨u,g,m,stop⟩ := c.trace
  obtain ⟨z,r,val,e,fr⟩ := Link.native (limit := 26) (by decide : 10+2 ≤ 48) (by decide)
    (by simp [isoArgs,Arg.dest]) GuessIsolate.fixed.2.2 ok c.start reg rfl rfl g stop 24
  rw [Link.ticks,show isoArgs.length = 12 from rfl,
    show 12+2*(12*d.es.length+4*(d.isolate C).val.es.length+1+1)+2 =
      14+2*GuessIsolate.time d C by unfold GuessIsolate.time; omega] at r
  exact ⟨z,r,s.frame (by decide) fr,e.trans m,val⟩

end DFVS.Flat.LinkStage
