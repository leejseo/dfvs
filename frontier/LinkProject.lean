import LinkProjectReach

/-! # A linked witness projection and containment test -/
namespace DFVS.Flat.LinkProject
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open LinkGate (Addr low high)
open Pivot (base)
open Induce (Mem)

variable {V : Type} [DecidableEq V] [Fintype V] {d : Indexed.Data V}
  {key : V → ℕ} {S A B R : Mask V} {q k j : ℕ} {y z : Data 48} {N : Mem}

def invert : List (Arg 48) := [.const 1 1,.bin .sub 25 1 25]
def check := (((copy (low 0) (low 5)).seq (copy (low 6) (high 0))).seq LinkPath.pick).seq
    (Segment.assignments invert)
def reset : List (Arg 48) := [.const 26 0,.const 47 0]
def project := (((Segment.assignments reset).seq LinkPath.boundary).seq reach).seq check

theorem project_good : project.Good :=
  (((Segment.assignments_good reset).seq LinkPath.boundary_good).seq reach_good).seq
    ((((copy_good _ _).seq (copy_good _ _)).seq LinkPath.pick_good).seq
      (Segment.assignments_good _))

omit [Fintype V] [DecidableEq V] in
theorem check_run (s : Loc y d q 0 0) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (r : GateLive.Checked q y.mem N key d B R) :
    ∃ z t, check.RunsTo (width q) y z t ∧ t ≤ 55+2*GateWitness.subsetCost d ∧
      z.mem = N ∧ z.regs 25 = (!(CutPick.pivot d B R).isSome).toNat := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  obtain ⟨L,H,hR,hB,hP⟩ := r.trace
  obtain ⟨u,rr,sr,mr,rfl⟩ := scatter (s := low 0) (t := low 5) s hv hm
    (by simp [low,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega)
    (by simpa [low,Addr.atQ] using hR)
  obtain ⟨v,rb,sb,_,rfl⟩ := scatter (s := low 6) (t := high 0) sr hv mr
    (by simp [low,Addr.atQ]; omega) (by simp [high,Addr.atQ]; omega)
    (by simpa [low,high,Addr.atQ] using hB)
  obtain ⟨z,t,rp,le,endp,flag⟩ := LinkPath.pick_run (j := 0) sb hq hP
  have hi := NetMasks.room hq
  have ok : Arg.Safe (width q) z invert := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,invert,Function.update]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  refine ⟨_,_,((rr.seq rb).seq rp).seq (Segment.assign ok),?_,(Arg.mem z invert).trans endp,?_⟩
  · unfold copyTime GateWitness.subsetCost invert
    simp only [List.length_cons,List.length_nil]
    omega
  · simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,invert,Function.update,flag]
    cases CutPick.pivot d B R <;> rfl

theorem execute (s : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (r : CutControl.Project q y.mem N key d S B (some A)) :
    ∃ z t, project.RunsTo (width q) y z t ∧
      t ≤ 246+2*((GateWitness.checkMeter d S B A).ram+6*d.vs.length) ∧
      z.mem = N ∧ z.regs 25 = (GateWitness.answer d S B (some A)).toNat := by
  obtain ⟨H,P,hA,hR,hB⟩ := r
  have ok : Arg.Safe (width q) y reset := by simp [reset,Arg.Safe,Arg.safe,Arg.value]
  have l : Loc (Arg.eval y reset) d q 0 0 :=
    ⟨rfl,s.volume,s.diag,s.size,s.endpos,s.arcpos,s.exponent,s.ctrl,s.base,s.wire,rfl⟩
  obtain ⟨u,boundary,lu,rfl⟩ := LinkPath.boundary_run l hv hm hA
  obtain ⟨v,_,rr,er,lv,mv,rfl⟩ := reach_run lu hv hA.words hR
  obtain ⟨z,_,rc,ec,mem,flag⟩ := check_run lv hv mv hB
  refine ⟨z,_,(((Segment.assign ok).seq boundary).seq rr).seq rc,?_,mem,flag⟩
  simp only [GateWitness.checkMeter,CutPath.boundaryCost,LinkGate.cost,
    reset,List.length_cons,List.length_nil]
  omega

end DFVS.Flat.LinkProject
