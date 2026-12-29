import LinkStage

/-! # Computing the isolated arc count and reinstalling the original graph -/
namespace DFVS.Flat.LinkStage
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open Induce (Mem arcs)
open CutStage (moveCost stage start save)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {C : Mask V}
  {q k j : ℕ} {y z : Data 48} {N : Mem}

def saveArgs : List (Arg 48) := [
  .copy 20 31,.copy 21 30,.const 22 10,.bin .mul 22 22 27]

def installArgs : List (Arg 48) := [
  .const 20 12,.bin .mul 20 20 27,.copy 21 24,.copy 22 31,
  .bin .sub 47 21 20,.const 0 2,.bin .div 47 47 0]

def restoreArgs : List (Arg 48) := [
  .const 20 10,.bin .mul 20 20 27,.bin .sub 21 30 31,.bin .add 21 20 21,.copy 22 31]

def saveCall := (Segment.assignments saveArgs).seq move
def install := (Segment.assignments installArgs).seq move
def restore := (Segment.assignments restoreArgs).seq move
def archive := (((LinkBanks.copy 20 0).seq saveCall).seq filter).seq install

theorem restore_good : restore.Good := (Segment.assignments_good _).seq move_good

theorem archive_good : archive.Good :=
  (((LinkBanks.copy_good _ _).seq ((Segment.assignments_good _).seq move_good)).seq
    filter_good).seq ((Segment.assignments_good _).seq move_good)

theorem small (hq : 0 < q) : Fits (width q) (14*q) :=
  (NetMasks.room hq).of_le (by omega)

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
    (lim : y.regs 24 = stage q+2*(d.isolate C).val.es.length)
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

def cost (d : Indexed.Data V) (C : Mask V) :=
  9*d.vs.length+2+moveCost d + GuessIsolate.cost d + moveCost (d.isolate C).val

theorem archive_run (s : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (e : CutLoad.Archive q y.mem N key d C) :
    ∃ z t, archive.RunsTo (width q) y z t ∧ t ≤ 56+2*cost d C ∧
      z.mem = N ∧ z.regs 47 = (d.isolate C).val.es.length ∧ Words (width q) N := by
  obtain ⟨A,B,P,c,b,h,g⟩ := e
  obtain ⟨x,t₁,l,wm,rfl⟩ := LinkPath.scatter (s := 20) (t := 0) (A := C) (key := key) (N := A)
    s hv hm (by decide) (by decide) (by rw [Nat.zero_mul]; exact c)
  obtain ⟨u,t₂,rfl,lu⟩ := save_run l hv wm b
  obtain ⟨v,t₃,lv,rfl,lim⟩ := filter_run lu (lt_of_lt_of_le (Nat.succ_pos _) hv) h
  obtain ⟨z,t₄,m,f,w⟩ := install_run lv hv h.words lim g
  refine ⟨z,_,((t₁.seq t₂).seq t₃).seq t₄,?_,m,f,w⟩
  have := GuessIsolate.time_le d C
  unfold cost LinkBanks.copyTime
  omega

theorem cost_eq (d : Indexed.Data V) (C : Mask V) :
    cost d C + moveCost d = CutStage.cost d C + 3*d.vs.length := by
  unfold cost CutStage.cost Publish.cost; omega

end DFVS.Flat.LinkStage
