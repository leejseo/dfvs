import ResidentISAGate

/-! # Linking the isolated separator path and testing its result flag -/
namespace DFVS.Flat.ResidentISA
open Cslib.WordRAM
open Link (Arg Segment Layout)
open Slots (width Words)
open Indexed (Mask zero)
open Induce (Mem)

structure CutRequest {V : Type} (y : Data 108) (d : Indexed.Data V) (q p j : ℕ) : Prop
    extends Header y d q where
  budget : y.regs 104 = p
  ticket : y.regs 103 = j

def pathArgs : List (Arg 108) := [
  .const 50 0,.const 51 1,.const 52 2,.copy 53 94,.copy 54 95,.copy 55 105,
  .copy 56 104,.const 57 0,.bin .mul 58 52 56,.copy 59 103,.const 60 0,.const 61 0,
  .const 62 0,.copy 64 97,.copy 65 98,.const 66 0]

def path := Link.call (Layout.low (by decide : 66+2 ≤ 108)) pathArgs (LinkPath.program false) 0 106

theorem path_good : path.Good := Link.call_good _ _ (LinkPath.fixed _) _ _

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W C S U : Mask V}
  {y z : Data 108} {q w p j : ℕ} {M N : Mem}

theorem CutRequest.frame (a : CutRequest y d q p j) (f : Keep y z) :
    CutRequest z d q p j :=
  ⟨a.toHeader.frame f,(f 104 (by unfold saved; decide)).trans a.budget,
    (f 103 (by unfold saved; decide)).trans a.ticket⟩

set_option maxHeartbeats 800000 in
theorem path_start (a : CutRequest y d q p j) (k : y.regs 105 = (d.isolate C).val.es.length)
    (hq : 0 < q) (hw : width q ≤ w) (hp : p ≤ q) :
    Arg.Safe w y pathArgs ∧
    LinkPath.Ready (LinkPorts.crop (by decide : 66+2 ≤ 108) (Arg.eval y pathArgs))
      (CutControl.config (d.isolate C).val q p false) (CutControl.entry y.mem p j) := by
  have hi := (NetMasks.room hq).mono hw
  have nv : (d.isolate C).val.vs = d.vs := by rw [Indexed.Data.val_isolate]
  constructor
  · simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,pathArgs,Function.update,a.budget]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  refine ⟨⟨?_,rfl,rfl⟩,a.exponent,a.ctrl⟩
  intro i
  fin_cases i <;>
    simp [LinkPorts.crop,Layout.low,Arg.eval,Arg.value,Arg.assign,Arg.dest,pathArgs,Function.update,
      LinkPath.layout,LinkPorts.high,CutControl.Bank.data,CutControl.entry,CutControl.config,
      a.volume,a.vertices,k,a.budget,a.ticket,nv,-Indexed.Data.val_isolate]

variable [Fintype V] [DecidableEq V]

theorem path_run (a : CutRequest y d q p j)
    (k : y.regs 105 = (d.isolate C).val.es.length)
    (hd : d.Valid) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (hw : width q ≤ w) (hy : y.Bounded w) (hp : p ≤ q)
    (e : CutControl.Driven w q y.mem N key (d.isolate C).val W S zero U p j false) :
    let r := (d.isolate C).val
    ∃ z t, path.RunsTo w y z t ∧
      t ≤ 20+40*LinkPath.pathFee r W S zero U p j false ∧
      z.mem = N ∧ Keep y z ∧ Words (width q) z.mem ∧
      z.regs 105 = r.es.length ∧ z.regs 106 = (r.side W S zero U p j).val.isSome.toNat := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  obtain ⟨ok,s⟩ := path_start a k hq hw hp
  have bound := LinkPorts.crop_bounded (by decide : 66+2 ≤ 108) hy ok
  have f : Link.At (LinkPath.program false) 0 ((LinkPath.path false).code 0 ++ [.halt 63]) :=
    Link.At.whole _
  obtain ⟨x,n,b,r,out,m,words,val,le⟩ := LinkPath.drive f.left
    (hd.isolate C) ((d.isolate_vol C).trans hv) (by omega) hw le_rfl bound s hm e
  have last := f.right.single
  rw [(LinkPath.path false).length] at last
  have stop := step_halt (w := w) (s := ⟨0+(LinkPath.path false).size,x⟩) last
  obtain ⟨z,g,v,mem,fr⟩ := Link.native (limit := 94) (by decide : 66+2 ≤ 108) (by decide)
    (by simp [pathArgs,Arg.dest]) (LinkPath.fixed false).2 ok bound (fun _ => rfl)
    rfl rfl r stop 106
  have eq : z.mem = N := mem.trans (out.state.mem.trans m)
  refine ⟨z,_,g,?_,eq,fun i hi => fr i hi.1 (by unfold saved at hi; omega),
    eq.symm ▸ words,(fr 105 (by decide) (by decide)).trans k,v.trans val⟩
  rw [Link.ticks,show pathArgs.length = 16 from rfl]
  omega

end DFVS.Flat.ResidentISA
