import LinkTerminals

/-!
# Calling graph workers below the saved selector registers

Registers 87 through 91 hold the root and graph parameters. The
budget, rank and subset size are not used in the short transfer calls.
-/
namespace DFVS.Flat.LinkSelect
open Cslib.WordRAM
open Link (Arg Layout Segment)
open LinkPorts (crop)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open Pivot (base)
open NetBuild (wireBase)
open Induce (Mem)

def workerArgs : List (Arg 92) := [
  .const 26 0,.copy 27 87,.const 28 8,.bin .mul 28 28 27,
  .const 0 2,.bin .mul 29 0 88,.bin .add 31 28 29,.bin .mul 30 0 89,.bin .add 30 31 30,
  .copy 32 90,.copy 33 91,.const 34 43,.bin .mul 0 27 27,.bin .mul 34 34 0,
  .const 35 4,.bin .mul 35 35 27,.bin .add 35 34 35,.const 47 0,.const 48 0]

def localData (y : Data 92) := crop (by decide : 48+2 ≤ 92) (Arg.eval y workerArgs)

def worker (A : Segment 48) (out : Fin 92) :=
  LinkPorts.exec (by decide : 48+2 ≤ 92) workerArgs A 47 out

theorem worker_good {A : Segment 48} (h : A.Good) (out : Fin 92) :
    (worker A out).Good := LinkPorts.exec_good _ _ h _ _

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {T R : Mask V}
  {y z : Data 92} {q p s w j : ℕ} {M N : Mem}

set_option maxHeartbeats 950000 in
theorem Input.init (s : Input y d q) (hv : d.vol ≤ q) (hw : width q ≤ w) :
    Arg.Safe w y workerArgs ∧ Loc (localData y) d q 0 0 := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := (NetMasks.room hq).mono hw
  unfold Indexed.Data.vol at hv
  constructor
  · simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,workerArgs,Function.update,
      s.volume,s.vertices,s.arcs]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  constructor
  all_goals first | rfl | exact s.volume | exact s.exponent | exact s.ctrl |
    simp [localData,crop,Layout.low,Arg.eval,Arg.value,Arg.assign,Arg.dest,workerArgs,
      Function.update,s.volume,s.vertices,s.arcs,base,wireBase]

structure Raw (y : Data 92) (d : Indexed.Data V) (q p s j : ℕ) : Prop extends Input y d q where
  target : y.regs 76 = s
  budget : y.regs 77 = p
  rank : y.regs 78 = j

def prepare := worker LinkExtract.prepare 71

def returnAnswer := worker (LinkBanks.copy 7 0) 0

theorem prepare_good : prepare.Good := worker_good LinkExtract.prepare_good 71
theorem return_good : returnAnswer.Good := worker_good (LinkBanks.copy_good _ _) 0

theorem prepare_run (a : Raw y d q p s j) (hv : d.vol ≤ q)
    (hm : Words (width q) y.mem) (hw : width q ≤ w) (hy : y.Bounded w)
    (e : GateResident.Prepared q y.mem N key d T) :
    ∃ z, prepare.RunsTo w y z (171+4*GateMachine.startCost d T) ∧
      z.mem = N ∧ Raw z d q p s j ∧ z.regs 71 = 12*q+(d.vs.filter T).length := by
  obtain ⟨ok,loc⟩ := a.init hv hw
  obtain ⟨x,r,m,val⟩ := LinkExtract.prepare_run loc hv hm e
  obtain ⟨z,go,reg,mem,f⟩ := LinkPorts.enter (off := 50)
    (by decide : 48+2 ≤ 92) (by decide) (by simp [workerArgs,Arg.dest])
    LinkExtract.prepare_good ok hy rfl hw r 47 71
  rw [Link.ticks,show workerArgs.length = 19 from rfl,
    show 19+2*(74+2*GateMachine.startCost d T+1)+2 = 171+4*GateMachine.startCost d T by omega] at go
  exact ⟨z,go,mem.trans m,⟨a.toInput.frame (fun i hi => f i (by omega) (by omega)),
    (f 76 (by decide) (by decide)).trans a.target,(f 77 (by decide) (by decide)).trans a.budget,
    (f 78 (by decide) (by decide)).trans a.rank⟩,reg.trans val⟩

theorem return_run (a : Input y d q) (hv : d.vol ≤ q)
    (hm : Words (width q) y.mem) (hw : width q ≤ w) (hy : y.Bounded w)
    (e : CutLoad.Copy q y.mem N key d R (7*q) 0) :
    ∃ z, returnAnswer.RunsTo w y z (57+36*d.vs.length) ∧
      z.mem = N ∧ z.regs 86 = y.regs 86 := by
  obtain ⟨ok,loc⟩ := a.init hv hw
  obtain ⟨x,r,_,_,m⟩ := LinkPath.scatter (s := 7) (t := 0) loc hv hm
    (by decide) (by decide) (key := key) (A := R) (N := N)
    (by rw [Nat.zero_mul]; exact e)
  obtain ⟨z,go,_,mem,f⟩ := LinkPorts.enter (off := 50)
    (by decide : 48+2 ≤ 92) (by decide) (by simp [workerArgs,Arg.dest])
    (LinkBanks.copy_good _ _) ok hy rfl hw r 47 0
  rw [Link.ticks,show workerArgs.length = 19 from rfl,
    show 19+2*(LinkBanks.copyTime d+1)+2 = 57+36*d.vs.length by unfold LinkBanks.copyTime; omega] at go
  exact ⟨z,go,mem.trans m,f 86 (by decide) (by decide)⟩

end DFVS.Flat.LinkSelect
