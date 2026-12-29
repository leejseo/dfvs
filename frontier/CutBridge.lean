import CutSide
import GateResult

/-! # The path controller in separator and terminal requests -/
namespace DFVS.Flat.CutControl
open Cslib.WordRAM
open Slots (width BankAt)
open CutLoad (narrow Archive)
open Induce (Mem)
open Indexed (Mask zero diff)
open MaskLoad (Setup)
open GateResident (Witness)

variable {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {d : Indexed.Data V}
    {W S T U C B L : Mask V} {w p q j : ℕ} {M N : Mem}

theorem cut (s : Setup q M key d) (hp : p ≤ q) (hw : width q ≤ w) (hj : Fits w j)
    (a : BankAt M key W (14*q)) (c : BankAt M key C (20*q))
    (u : BankAt M key U (21*q)) (l : BankAt M key S (22*q))
    (t : Pool.Computed q M N key d W C S U p j) :
    let r := (d.isolate C).val
    ∃ X Y P, Archive q M X key d C ∧
      Driven w q X Y key r W S zero U p j false ∧
      Pool.Finish q Y P key r (r.side W S zero U p j).val ∧
      CutStage.Closed q P N key d := by
  obtain ⟨X,Y,P,x,y,o,b⟩ := t.trace
  have f := narrow s.hq x.keep
  have k : Setup q X key (d.isolate C).val :=
    ⟨s.hd.isolate C,s.hn,(d.isolate_vol C).trans s.hv,x.words,x.graph⟩
  have z := CutLoad.path k (.cut (a.frame s.hn.lt (f.sub le_rfl (by omega)))
    (l.frame s.hn.lt (f.sub (by omega) (by omega)))
    (u.frame s.hn.lt (f.sub (by omega) (by omega)))) y.trace
  exact ⟨X,Y,P,CutLoad.archive s c x,drive k (by omega) hw hj z.1,o,b⟩

def Project (q : ℕ) (P N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (S B : Mask V) : Option (Mask V) → Prop
  | none => N = P
  | some a => ∃ H R,
    RegionStage.Stage q key d P H (Pivot.base q) (CutPath.boundaryCost d) (d.boundary a).val ∧
    GateResident.Reach q H R key d S (d.boundary a).val ∧
    GateLive.Checked q R N key d B (GateWitness.projected d S a)

theorem gate (s : Setup q M key d) (hp : p ≤ 2*q) (hw : width q ≤ w) (hj : Fits w j)
    (t : Witness q M N key d W C L T p B j) :
    let S := diff L C
    ∃ P, Driven w q M P key d W S T zero p j true ∧
      Project q P N key d S B (d.side W S T zero p j).val := by
  obtain ⟨P,f,y⟩ := t.trace
  refine ⟨P,drive s hp hw hj f,?_⟩
  cases h : (d.side W (diff L C) T zero p j).val <;> rw [h] at y <;> exact y

theorem witness_fee (d : Indexed.Data V) (W S T : Mask V) (p : ℕ) (B : Mask V) (j : ℕ) :
    (CutPath.side d W S T zero p j).ram + CutLoad.excess d (mode true) + 9 +
      (match (d.side W S T zero p j).val with
       | none => 0
       | some a => (GateWitness.checkMeter d S B a).ram + 6*d.vs.length) ≤
        GateMachine.fee d W S T p B j := by
  rw [GateMachine.fee,GateWitness.meter]
  cases h : (d.side W S T zero p j).val <;>
    simp only [mode,if_true,CutLoad.excess,CutPath.Meter.add,CutPath.Meter.charge] <;> omega

theorem cut_fee (d : Indexed.Data V) (W C S U : Mask V) (p j : ℕ) :
    let r := (d.isolate C).val
    CutStage.cost d C + 3*d.vs.length +
      ((CutPath.side r W S zero U p j).ram + CutLoad.excess r (mode false) + 9) +
      (Pool.finishMeter r (r.side W S zero U p j).val).ram ≤
        CutLoad.charge d W C S U p j := by
  have nv : (d.isolate C).val.vs.length = d.vs.length := by rw [Indexed.Data.val_isolate]
  simp only [CutLoad.charge,Pool.charge,Pool.meter,CutPath.Meter.charge,CutPath.Meter.add,
    mode,Bool.false_eq_true,if_false,CutLoad.excess]
  omega

end DFVS.Flat.CutControl
