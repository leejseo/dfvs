import ResidentISAFrame

/-! # Loading the terminal guard and checking the sum of the budgets -/
namespace DFVS.Flat.ResidentISA
open Cslib.WordRAM
open Link (Arg Segment Layout)
open Slots (width Words BankAt)
open Indexed (Mask)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {T : Mask V}
  {y z : Data 108} {q w h b D s j : ℕ} {N : Mem}

structure Request (y : Data 108) (d : Indexed.Data V) (q h b D s j : ℕ) : Prop
    extends Header y d q where
  terminals : y.regs 99 = h
  budget : y.regs 100 = b
  depth : y.regs 101 = D
  target : y.regs 102 = s
  ticket : y.regs 103 = j

theorem Request.frame (a : Request y d q h b D s j) (f : Keep y z) :
    Request z d q h b D s j :=
  ⟨a.toHeader.frame f,(f 99 (by unfold saved; decide)).trans a.terminals,
    (f 100 (by unfold saved; decide)).trans a.budget,
    (f 101 (by unfold saved; decide)).trans a.depth,
    (f 102 (by unfold saved; decide)).trans a.target,
    (f 103 (by unfold saved; decide)).trans a.ticket⟩

def guardArgs : List (Arg 108) := [
  .const 0 0,.const 1 1,.const 2 2,.const 3 8,.bin .mul 3 3 94,
  .bin .mul 4 2 95,.bin .add 4 3 4,.const 5 23,.bin .mul 5 5 94,
  .copy 6 99,.copy 7 100,.copy 8 101,.copy 9 102,.const 10 0,.const 11 0,
  .const 12 0,.const 13 0]

def guard := Link.call (Layout.low (by decide : 13+2 ≤ 108)) guardArgs GateGuard.program 0 106

theorem guard_good : guard.Good := Link.call_good _ _ GateGuard.fixed.2 _ _

set_option maxHeartbeats 800000 in
theorem guard_run (a : Request y d q h b D s j) (k : MaskLoad.Setup q y.mem key d)
    (hh : h ≤ q) (hb : b ≤ q) (hw : width q ≤ w) (hy : y.Bounded w)
    (zero : y.regs 107 = 0) (ht : BankAt y.mem key T (23*q))
    (copy : CutLoad.Copy q y.mem N key d T (23*q) 0) :
    ∃ z t, guard.RunsTo w y z t ∧ t ≤ 19+2*GateGuard.cost d ∧ z.mem = N ∧
      Keep y z ∧ z.regs 106 = (decide ((d.card T).val ≤ h ∧ D+s ≤ h+b)).toNat ∧
      z.regs 107 = 0 ∧ Words (width q) z.mem := by
  have hi := NetMasks.room k.hq
  have v := k.hv
  unfold Indexed.Data.vol at v
  have ok : Arg.Safe w y guardArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,guardArgs,Function.update,
      a.volume,a.vertices]
    repeat' first | apply And.intro | exact (hi.mono hw).of_le (by omega)
  have g := GateGuard.execute k hh hb hw (a.depth ▸ hy.1 101) (a.target ▸ hy.1 102) ht copy
  let x := (GateGuard.entry y.mem q).data (GateGuard.config q d h b D s)
  have reg (r : Fin 13) :
      (Arg.eval y guardArgs).regs ((Layout.low (by decide : 13+2 ≤ 108)).reg r) = x.regs r := by
    fin_cases r <;> first | rfl | simp [x,GateGuard.entry,GateGuard.config,GateGuard.Bank.data,
      Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,guardArgs,Function.update,
      a.volume,a.vertices,a.terminals,a.budget,a.depth,a.target]
  obtain ⟨u,i,t,r,m,_,_,stop,le⟩ := g.trace
  obtain ⟨z,f,flag,mem,fr⟩ := Link.native (limit := 94) (by decide : 13+2 ≤ 108) (by decide)
    (by simp [guardArgs,Arg.dest]) GateGuard.fixed.2.2 ok g.start reg rfl rfl r stop 106
  have eq : z.mem = N := mem.trans m
  refine ⟨z,_,f,?_,eq,fun i hi => fr i hi.1 (by unfold saved at hi; omega),flag,
    (fr 107 (by decide) (by decide)).trans zero,eq.symm ▸ copy.fits k.hm (hi.of_le (by omega))⟩
  rw [Link.ticks,show guardArgs.length = 17 from rfl]
  omega

end DFVS.Flat.ResidentISA
