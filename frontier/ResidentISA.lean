import LinkPoolEnd
import GateGuard

/-! # Register convention of the two resident pool requests -/
namespace DFVS.Flat.ResidentISA
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open Pivot (base)
open NetBuild (wireBase)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {C : Mask V}
  {y z u : Data 108} {q w m : ℕ} {M N : Mem}

def saved (i : Fin 108) := 94 ≤ i.val ∧ i.val ≤ 104
def Keep (y z : Data 108) := ∀ i, saved i → z.regs i = y.regs i

theorem Keep.trans (a : Keep y z) (b : Keep z u) : Keep y u :=
  fun i hi => (b i hi).trans (a i hi)

structure Header (y : Data 108) (d : Indexed.Data V) (q : ℕ) : Prop where
  volume : y.regs 94 = q
  vertices : y.regs 95 = d.vs.length
  arcs : y.regs 96 = d.es.length
  exponent : y.regs 97 = width q
  ctrl : y.regs 98 = 2*2^width q

theorem Header.frame (h : Header y d q) (f : Keep y z) : Header z d q :=
  ⟨(f 94 (by unfold saved; decide)).trans h.volume,(f 95 (by unfold saved; decide)).trans h.vertices,
    (f 96 (by unfold saved; decide)).trans h.arcs,(f 97 (by unfold saved; decide)).trans h.exponent,
    (f 98 (by unfold saved; decide)).trans h.ctrl⟩

def workerArgs (m : Fin 108) : List (Arg 108) := [
  .copy 1 m,.const 26 0,.copy 27 94,.const 28 8,.bin .mul 28 28 27,
  .const 0 2,.bin .mul 29 0 95,.bin .mul 30 0 1,.bin .add 31 28 29,.bin .add 30 31 30,
  .copy 32 97,.copy 33 98,.const 34 43,.bin .mul 0 27 27,.bin .mul 34 34 0,
  .const 35 4,.bin .mul 35 35 27,.bin .add 35 34 35,.const 47 0,.const 48 0]

def load (y : Data 108) (m : Fin 108) :=
  LinkPorts.crop (by decide : 48+2 ≤ 108) (Arg.eval y (workerArgs m))

def worker (m : Fin 108) (A : Segment 48) :=
  LinkPorts.exec (by decide : 48+2 ≤ 108) (workerArgs m) A 47 105

theorem worker_good (m : Fin 108) {A : Segment 48} (h : A.Good) :
    (worker m A).Good := LinkPorts.exec_good _ _ h _ _

set_option maxHeartbeats 1100000 in
theorem Header.init {r : Fin 108} {D : Indexed.Data V} (s : Header y d q)
    (hv : D.vol ≤ q) (hw : width q ≤ w)
    (hv' : D.vs.length = d.vs.length) (ha : y.regs r = D.es.length) :
    Arg.Safe w y (workerArgs r) ∧ Loc (load y r) D q 0 0 := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := (NetMasks.room hq).mono hw
  have n : y.regs 95 = D.vs.length := s.vertices.trans hv'.symm
  unfold Indexed.Data.vol at hv
  constructor
  · simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,workerArgs,Function.update,
      s.volume,n,ha]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  constructor
  all_goals first | rfl | exact s.volume | exact s.exponent | exact s.ctrl |
    simp [load,LinkPorts.crop,Link.Layout.low,Arg.eval,Arg.value,Arg.assign,Arg.dest,workerArgs,
      Function.update,s.volume,n,ha,base,wireBase]

theorem worker_run {r : Fin 108} {A : Segment 48} {x : Data 48} {t : ℕ}
    (ha : A.Good) (ok : Arg.Safe w y (workerArgs r)) (hw : width q ≤ w) (hy : y.Bounded w)
    (go : A.RunsTo (width q) (load y r) x t) :
    ∃ z, (worker r A).RunsTo w y z (24+2*t) ∧ z.mem = x.mem ∧ Keep y z ∧
      z.regs 105 = x.regs 47 := by
  obtain ⟨z,e,v,l,f⟩ := LinkPorts.enter (off := 50)
    (by decide : 48+2 ≤ 108) (by decide) (by simp [workerArgs,Arg.dest])
    ha ok hy rfl hw go 47 105
  rw [Link.ticks,show (workerArgs r).length = 20 from rfl,
    show 20+2*(t+1)+2 = 24+2*t by omega] at e
  exact ⟨z,e,l,fun i hi => by unfold saved at hi; exact f i (by omega) (by omega),v⟩

def archive := worker 96 LinkStage.archive
def restore := worker 96 LinkStage.restore
def reject := worker 96 (LinkStage.finish false)

theorem archive_good : archive.Good := worker_good _ LinkStage.archive_good
theorem restore_good : restore.Good := worker_good _ LinkStage.restore_good
theorem reject_good : reject.Good := worker_good _ (LinkStage.finish_good false)

end DFVS.Flat.ResidentISA
