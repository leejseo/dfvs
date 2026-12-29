import ResidentISAGuard

/-! # Entering the selector from the isolated graph -/
namespace DFVS.Flat.ResidentISA
open Cslib.WordRAM
open Link (Arg Segment Layout)
open Slots (width Words)
open Indexed (Mask diff)
open Induce (Mem)

def selectArgs : List (Arg 108) := [
  .copy 76 102,.bin .add 77 101 102,.copy 78 103,.copy 87 94,.copy 88 95,
  .copy 89 105,.copy 90 97,.copy 91 98,.const 92 0]

def choose := Link.call (Layout.low (by decide : 92+2 ≤ 108)) selectArgs LinkSelect.full 0 106

theorem choose_good : choose.Good := Link.call_good _ _ LinkSelect.full_fixed _ _

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W C L T : Mask V}
  {y z : Data 108} {q w h b D s j : ℕ} {M N : Mem}

theorem choose_start (a : Request y d q h b D s j) (k : y.regs 105 = (d.isolate C).val.es.length)
    (hq : 0 < q) (hw : width q ≤ w) (hp : D+s ≤ 2*q) :
    Arg.Safe w y selectArgs ∧
    LinkSelect.Raw (LinkPorts.crop (by decide : 92+2 ≤ 108) (Arg.eval y selectArgs))
      (d.isolate C).val q (D+s) s j := by
  have hi := (NetMasks.room hq).mono hw
  have nv : (d.isolate C).val.vs = d.vs := by rw [Indexed.Data.val_isolate]
  constructor
  · simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,selectArgs,Function.update,
      a.depth,a.target]
    exact hi.of_le (by omega)
  refine ⟨⟨a.volume,?_,k,a.exponent,a.ctrl⟩,a.target,?_,a.ticket⟩
  · rw [nv]; exact a.vertices
  · simp [LinkPorts.crop,Layout.low,Arg.eval,Arg.assign,Arg.dest,Arg.value,Function.update,
      selectArgs,a.depth,a.target]

variable [Fintype V] [DecidableEq V]

theorem choose_run (a : Request y d q h b D s j)
    (k : y.regs 105 = (d.isolate C).val.es.length)
    (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (hw : GateMachine.bits q (D+s) j ≤ w) (hy : y.Bounded w) (hp : D+s ≤ 2*q)
    (e : GateResident.Selected q y.mem N key (d.isolate C).val W C L T (D+s) s j) :
    ∃ z t, choose.RunsTo w y z t ∧
      t ≤ 11+86*GateMachine.cost (d.isolate C).val W (diff L C) T (D+s) s j ∧
      z.mem = N ∧ Keep y z ∧ Words (width q) z.mem := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  obtain ⟨ok,raw⟩ := choose_start a k hq (le_trans (le_max_left _ _) hw) hp
  have bound := LinkPorts.crop_bounded (by decide : 92+2 ≤ 108) hy ok
  have f : Link.At LinkSelect.full 0 (LinkSelect.selector.code 0 ++ [.halt 86]) := Link.At.whole _
  obtain ⟨x,n,r,m,val,_,le⟩ := LinkSelect.run f.left raw ((d.isolate_vol C).trans hv)
    hp hw bound hm e
  have last := f.right.single
  rw [LinkSelect.selector.length] at last
  have stop := step_halt (w := w) (s := ⟨0+LinkSelect.selector.size,x⟩) last
  obtain ⟨z,g,_,mem,fr⟩ := Link.native (limit := 94) (by decide : 92+2 ≤ 108) (by decide)
    (by simp [selectArgs,Arg.dest]) LinkSelect.full_fixed.2 ok bound (fun _ => rfl)
    rfl rfl r stop 106
  have eq : z.mem = N := mem.trans m
  refine ⟨z,_,g,?_,eq,fun i hi => fr i hi.1 (by unfold saved at hi; omega),?_⟩
  · rw [Link.ticks,show selectArgs.length = 9 from rfl]; omega
  · obtain ⟨_,_,_,b,c⟩ := e
    rw [eq]
    exact c.fits b.words ((NetMasks.room hq).of_le (by omega))

end DFVS.Flat.ResidentISA
