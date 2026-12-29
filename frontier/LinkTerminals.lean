import LinkExtract

/-! # Loading the current terminal keys and clearing both subset banks -/
namespace DFVS.Flat.LinkExtract
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open LinkGate (low high Addr)
open LinkProject (copy copy_good copyTime)
open Pivot (base)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {T : Mask V}
  {q k j : ℕ} {y z : Data 48} {N : Mem}

def clearArgs : List (Arg 48) := [.const 16 6,.bin .mul 16 16 27,.bin .add 16 34 16]

def clear := (Segment.assignments clearArgs).seq LinkGate.clear

theorem clear_good : clear.Good :=
  (Segment.assignments_good _).seq (Link.call_good _ _ SccReset.fixed.2 _ _)

theorem clear_run (s : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (r : SccReset.Cleared (width q) q (base q) y.mem N key d) :
    ∃ z, clear.RunsTo (width q) y z (12+2*SccReset.cost d) ∧
      Loc z d q k j ∧ z.mem = N := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have lo := Pivot.low hq
  have ok : Arg.Safe (width q) y clearArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,clearArgs,Function.update,s.volume,s.base]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := Arg.eval y clearArgs
  have fr : LinkFlow.Keeps y x := fun i h => Arg.away _ _ _ (by simp [clearArgs,Arg.dest]; omega)
  have addr : LinkGate.Addresses x (x.regs 14) (x.regs 15) (base q+6*q) := by
    refine ⟨rfl,rfl,?_⟩
    simp [x,Arg.eval,Arg.assign,Arg.value,Arg.dest,clearArgs,Function.update,s.volume,s.base]
  have g := LinkForward.same s fr
  obtain ⟨z,u,_,mem,f⟩ := LinkGate.wipe g addr hv hm (by omega) (hi.of_le (by omega))
    (key := key) (N := N) (by rw [Nat.add_sub_cancel]; exact r)
  have e := (Segment.assign ok).seq u
  rw [show clearArgs.length = 3 from rfl,
    show 3+(9+2*SccReset.cost d) = 12+2*SccReset.cost d by omega] at e
  exact ⟨z,e,LinkForward.same g f,mem⟩

def prepare := ((((copy (low 23) (low 0)).seq extract).seq clear).seq
    (copy (high 6) (low 6))).seq (copy (high 6) (low 7))

theorem prepare_good : prepare.Good :=
  ((((copy_good _ _).seq good).seq clear_good).seq (copy_good _ _)).seq (copy_good _ _)

theorem prepare_run (s : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (r : GateResident.Prepared q y.mem N key d T) :
    ∃ z, prepare.RunsTo (width q) y z (74+2*GateMachine.startCost d T) ∧
      z.mem = N ∧ z.regs 47 = 12*q+(d.vs.filter T).length := by
  obtain ⟨A,B,H,L,a,l,h,m,c⟩ := r
  obtain ⟨u,send,su,mu,rfl⟩ := LinkProject.scatter (s := low 23) (t := low 0) s hv hm
    (by simp [low,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega)
    (by simpa [low,Addr.atQ] using a)
  obtain ⟨v,list,sv,rfl,mv⟩ := execute su hv mu l
  obtain ⟨x,wipe,sx,rfl⟩ := clear_run sv hv mv h
  obtain ⟨w,init,sw,mw,rfl⟩ := LinkProject.scatter (s := high 6) (t := low 6) sx hv h.words
    (by simp [high,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega)
    (by simpa [high,low,Addr.atQ] using m)
  obtain ⟨z,last,sz,_,mem⟩ := LinkProject.scatter (s := high 6) (t := low 7) sw hv mw
    (by simp [high,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega)
    (by simpa [high,low,Addr.atQ] using c)
  refine ⟨z,?_,mem,sz.rounds⟩
  rw [show 74+2*GateMachine.startCost d T =
    copyTime d+(17+2*Reinsert.listTime d T)+(12+2*SccReset.cost d)+copyTime d+copyTime d by
      unfold copyTime GateMachine.startCost Publish.cost; omega]
  exact (((send.seq list).seq wipe).seq init).seq last

end DFVS.Flat.LinkExtract
