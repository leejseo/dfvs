import ResidentISATrial

/-! # Selecting a terminal trace, including the guard and isolation -/
namespace DFVS.Flat.ResidentISA
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (width Words)
open Indexed (Mask diff)
open Induce (Mem)

def accept := (archive.seq choose).seq restore
def gate := guard.seq (Segment.choose (.eq 106 107) reject accept)

theorem gate_good : gate.Good :=
  guard_good.seq (Segment.Good.choose _ reject_good
    ((archive_good.seq choose_good).seq restore_good))

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ}
  {W C L T : Mask V} {y z : Data 108} {q w h b D s j : ℕ} {M N : Mem}

def gateBill (d : Indexed.Data V) (W C L T : Mask V) (h b D s j : ℕ) :=
  19+2*GateGuard.cost d +
    if (d.card T).val ≤ h ∧ D+s ≤ h+b then
      201+4*(LinkStage.cost d C+CutStage.moveCost d)+
        86*GateMachine.cost (d.isolate C).val W (diff L C) T (D+s) s j
    else 123+4*(Pool.finishMeter d none).ram

theorem gateBill_le (hd : d.Valid) (W C L T : Mask V) (h b D s j : ℕ) :
    gateBill d W C L T h b D s j + 2 ≤ 2580*(d.traceChoice W C L T h b D s j).time := by
  have l := GateGuard.charge_le hd W C L T h b D s j
  have e := LinkStage.cost_eq d C
  simp only [gateBill,GatePool.charge,GatePool.meter] at l ⊢
  by_cases f : (d.card T).val ≤ h ∧ D+s ≤ h+b <;>
    simp only [f,and_self,if_true,if_false,CutPath.Meter.charge,CutPath.Meter.add,GateWitness.countMeter,
    GateGuard.cost,Publish.cost,CheckMask.cost] at * <;> omega

theorem gate_run (a : Request y d q h b D s j) (k : MaskLoad.Setup q y.mem key d)
    (hh : h ≤ q) (hb : b ≤ q) (hw : width q ≤ w) (hy : y.Bounded w) (zero : y.regs 107 = 0)
    (hi : D+s ≤ h+b → GateMachine.bits q (D+s) j ≤ w)
    (ht : Slots.BankAt y.mem key T (23*q))
    (e : GateResident.Computed q y.mem N key d W C L T h b D s j) :
    ∃ z t, gate.RunsTo w y z t ∧ t ≤ gateBill d W C L T h b D s j ∧
      z.mem = N ∧ Keep y z := by
  obtain ⟨P,c,_,ex⟩ := e.trace
  obtain ⟨x,t,g,le,rfl,f,test,zx,w⟩ := guard_run a k hh hb hw hy zero ht c
  have hx := (g (Link.At.whole (guard.code 0))).bounded hy
  have ax := a.frame f
  have hv := k.hv
  by_cases e : (d.card T).val ≤ h ∧ D+s ≤ h+b
  · rw [if_pos e] at ex
    have br : ¬(Cond.eq 106 107).Holds x := by
      change x.regs 106 ≠ x.regs 107
      rw [test,decide_eq_true e,zx]
      exact one_ne_zero
    obtain ⟨X,Y,save,tryIt,close⟩ := ex
    obtain ⟨m,_,r,l,rfl,fm,lim,wm⟩ := archive_run ax.toHeader hv w hw hx save
    have hm := (r (Link.At.whole (archive.code 0))).bounded hx
    have ay := ax.frame fm
    obtain ⟨u,_,v,lv,rfl,fu,wu⟩ := choose_run ay lim hv wm (hi e.2) hm (by omega) tryIt
    have hu := (v (Link.At.whole (choose.code 0))).bounded hm
    obtain ⟨z,q,mz,fz⟩ := restore_run (ay.toHeader.frame fu) hv wu hw hu close
    have y₁ := (r.seq v).seq q
    refine ⟨z,_,g.seq (y₁.no reject br),?_,mz,((f.trans fm).trans fu).trans fz⟩
    rw [gateBill,if_pos e]
    omega
  · rw [if_neg e] at ex
    have br : (Cond.eq 106 107).Holds x := by
      change x.regs 106 = x.regs 107
      rw [test,decide_eq_false e,zx]
      rfl
    obtain ⟨z,t,r,l,mz,fz⟩ := returned ax.toHeader hv w hw hx rfl ax.arcs ex
    refine ⟨z,_,g.seq (r.yes accept br),?_,mz,f.trans fz⟩
    rw [gateBill,if_neg e]
    omega

end DFVS.Flat.ResidentISA
