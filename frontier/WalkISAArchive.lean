import WalkISAJobs
import CheckSet

/-! # Linking the three copies and the isolation filter -/
namespace DFVS.Flat.WalkCheck
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open Induce (Mem arcs)
open CutStage (moveCost start)
open LinkStage (move move_good move_run small)
def stage (q : ℕ) := 10*q
def save (q : ℕ) := 12*q

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {C : Mask V}
  {q k j a b i : ℕ} {y z : Data 48} {N : Mem}

def isoArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 31,.copy 3 30,.const 4 10,.bin .mul 4 4 27,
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

def saveArgs : List (Arg 48) := [
  .copy 20 31,.copy 21 30,.const 22 12,.bin .mul 22 22 27]

def installArgs : List (Arg 48) := [
  .const 20 10,.bin .mul 20 20 27,.copy 21 47,.copy 22 31,
  .bin .sub 47 21 20,.const 0 2,.bin .div 47 47 0]

def restoreArgs : List (Arg 48) := [
  .const 20 12,.bin .mul 20 20 27,.bin .sub 21 30 31,.bin .add 21 20 21,.copy 22 31]

def saveCall := (Segment.assignments saveArgs).seq move
def install := (Segment.assignments installArgs).seq move
def restore := (Segment.assignments restoreArgs).seq move
def archive := ((filter.seq (Segment.assignments [.copy 47 24])).seq saveCall).seq install

theorem restore_good : restore.Good := (Segment.assignments_good _).seq move_good

theorem archive_good : archive.Good :=
  ((filter_good.seq (Segment.assignments_good _)).seq ((Segment.assignments_good _).seq move_good)).seq ((Segment.assignments_good _).seq move_good)


theorem save_run (s : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (e : Copy.Copied (width q) y.mem N (start q d) (save q) (arcs key d)) :
    ∃ z, saveCall.RunsTo (width q) y z (13+2*moveCost d) ∧
      z.mem = N ∧ Loc z d q k j := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have h := small hq
  unfold Indexed.Data.vol at hv
  let x := Arg.eval y saveArgs
  have ok : Arg.Safe (width q) y saveArgs := by
    simp [Arg.Safe,Arg.safe,Arg.assign,Arg.value,Arg.dest,saveArgs,Function.update,
      s.volume]
    repeat' first | apply And.intro | exact h.of_le (by omega)
  have a : x.regs 20 = (start q d) := by exact s.arcpos
  have b : x.regs 21 = (start q d)+2*d.es.length := by exact s.endpos
  have c : x.regs 22 = (save q) := by simp [x,Arg.eval,Arg.assign,Arg.value,Arg.dest,saveArgs,Function.update,s.volume,save]
  obtain ⟨z,g,m,_,fr⟩ := move_run (y := x) hm h hq a b c
    (by unfold start; omega) (by unfold save; omega) e
  have f : LinkFlow.Keeps y x := fun i hi => Arg.away _ _ _ (by simp [saveArgs,Arg.dest]; omega)
  refine ⟨z,?_,m,LinkForward.same s (f.trans fr)⟩
  rw [show 13+2*moveCost d = saveArgs.length+(9+2*moveCost d) by
    rw [show saveArgs.length = 4 from rfl]; omega]
  exact (Segment.assign ok).seq g

theorem restore_run (s : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (e : Copy.Copied (width q) y.mem N (save q) (start q d) (arcs key d)) :
    ∃ z, restore.RunsTo (width q) y z (14+2*moveCost d) ∧
      z.mem = N ∧ Loc z d q k j := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have h := small hq
  unfold Indexed.Data.vol at hv
  let x := Arg.eval y restoreArgs
  have ok : Arg.Safe (width q) y restoreArgs := by
    simp [Arg.Safe,Arg.safe,Arg.assign,Arg.value,Arg.dest,restoreArgs,Function.update,
      s.volume,s.arcpos,s.endpos]
    repeat' first | apply And.intro | exact h.of_le (by omega)
  have a : x.regs 20 = (save q) := by simp [x,Arg.eval,Arg.assign,Arg.value,Arg.dest,restoreArgs,Function.update,s.volume,save]
  have b : x.regs 21 = (save q)+2*d.es.length := by simp [x,Arg.eval,Arg.assign,Arg.value,Arg.dest,restoreArgs,Function.update,
    s.volume,s.endpos,s.arcpos,save]
  have c : x.regs 22 = (start q d) := by exact s.arcpos
  obtain ⟨z,g,m,_,fr⟩ := move_run (y := x) hm h hq a b c
    (by unfold save; omega) (by unfold start; omega) e
  have f : LinkFlow.Keeps y x := fun i hi => Arg.away _ _ _ (by simp [restoreArgs,Arg.dest]; omega)
  refine ⟨z,?_,m,LinkForward.same s (f.trans fr)⟩
  rw [show 14+2*moveCost d = restoreArgs.length+(9+2*moveCost d) by
    rw [show restoreArgs.length = 5 from rfl]; omega]
  exact (Segment.assign ok).seq g

theorem install_run (s : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (lim : y.regs 47 = stage q+2*(d.isolate C).val.es.length)
    (e : Copy.Copied (width q) y.mem N (stage q) (start q d) (arcs key (d.isolate C).val)) :
    ∃ z, install.RunsTo (width q) y z (16+2*moveCost (d.isolate C).val) ∧
      z.mem = N ∧ z.regs 47 = (d.isolate C).val.es.length ∧ Words (width q) N := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have h := small hq
  have le := GuessIsolate.size_le d C
  unfold Indexed.Data.vol at hv
  let x := Arg.eval y installArgs
  have ok : Arg.Safe (width q) y installArgs := by
    simp [Arg.Safe,Arg.safe,Arg.assign,Arg.value,Arg.dest,installArgs,Function.update,
      s.volume,lim,stage,-Indexed.Data.val_isolate]
    repeat' first | apply And.intro | exact h.of_le (by omega)
  have a : x.regs 20 = stage q := by
    simp [x,Arg.eval,Arg.assign,Arg.value,Arg.dest,installArgs,Function.update,s.volume,stage]
  have c : x.regs 22 = start q d := s.arcpos
  obtain ⟨z,g,m,w,fr⟩ := move_run (y := x) hm h hq a lim c
    (by unfold stage; omega) (by unfold start; omega) e
  refine ⟨z,?_,m,?_,w⟩
  · rw [show 16+2*moveCost (d.isolate C).val =
      installArgs.length+(9+2*moveCost (d.isolate C).val) by
        rw [show installArgs.length = 7 from rfl]; omega]
    exact (Segment.assign ok).seq g
  · rw [fr 47 (by decide)]
    simp [x,Arg.eval,Arg.assign,Arg.value,Arg.dest,installArgs,Function.update,s.volume,lim,stage]

def cost (d : Indexed.Data V) (X : Mask V) := 14+2*GuessIsolate.time d X+1+
    (13+2*moveCost d)+(16+2*moveCost (d.isolate X).val)

theorem archive_run {A B : Mem} (s : Loc y d q k j) (hv : d.vol ≤ q)
    (f : GuessIsolate.Built (width q) q (start q d) (stage q) 0 y.mem A key d C)
    (b : Copy.Copied (width q) A B (start q d) (save q) (arcs key d))
    (e : Copy.Copied (width q) B N (stage q) (start q d) (arcs key (d.isolate C).val)) :
    ∃ z, archive.RunsTo (width q) y z (cost d C) ∧ z.mem = N ∧
      z.regs 47 = (d.isolate C).val.es.length ∧ Words (width q) N := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  obtain ⟨u,r,h,rfl,eq⟩ := filter_run s hq f
  have ok : Arg.Safe (width q) u [.copy 47 24] := ⟨trivial,trivial⟩
  have hu : Loc (Arg.eval u [.copy 47 24]) d q k (stage q+2*(d.isolate C).val.es.length) :=
    ⟨h.budget,h.volume,h.diag,h.size,h.endpos,h.arcpos,h.exponent,h.ctrl,h.base,h.wire,eq⟩
  obtain ⟨v,g,rfl,l⟩ := save_run hu hv f.words b
  obtain ⟨z,t,m,qv,w⟩ := install_run l hv
    (b.fits f.words ((small hq).of_le (by omega))) l.rounds e
  exact ⟨z,((r.seq (Segment.assign ok)).seq g).seq t,m,qv,w⟩

end DFVS.Flat.WalkCheck
