import LinkProject
import LinkChoice

/-! # The full witness computation in one standard program -/
namespace DFVS.Flat.LinkWitness
open Cslib.WordRAM
open Link (Arg Segment At)
open CutControl (Bank config entry Project)
open LinkPath (Ready)
open Slots (width Words)
open Indexed (Mask zero diff)
open Induce (Mem)
open GateWitness (answer checkMeter)

def reject := Segment.assignments (R := 66) [.const 61 0]
def finish := Segment.choose (.eq 63 50) reject (LinkPath.worker LinkProject.project)
def witness := (LinkPath.path true).seq finish
def program := witness.close 61

theorem good : witness.Good :=
  (LinkPath.path_good true).seq (Segment.Good.choose _ (Segment.assignments_good _)
    (LinkPath.worker_good LinkProject.project_good))

theorem fixed : Link.Fixed program := Segment.close_fixed good 61

variable {V : Type} [Fintype V] [DecidableEq V]
  {d : Indexed.Data V} {key : V → ℕ} {W C L T S B : Mask V}
  {y z : Data 66} {q p w j pc : ℕ} {b : Bank} {o : Option (Mask V)}
  {Q : Program .standard 66} {M N : Mem}

def projection (d : Indexed.Data V) (S B : Mask V) : Option (Mask V) → ℕ
  | none => 0
  | some a => (checkMeter d S B a).ram + 6*d.vs.length

theorem return_run (s : Ready y (config d q p true) b) (hv : d.vol ≤ q)
    (hw : width q ≤ w) (hy : y.Bounded w) (hm : Words (width q) b.mem)
    (f : y.regs 63 = o.isSome.toNat) (e : Project q b.mem N key d S B o) :
    ∃ z n, finish.RunsTo w y z n ∧ z.mem = N ∧ z.regs 61 = (answer d S B o).toNat ∧
      n ≤ 20*projection d S B o + 2 := by
  have l : y.regs 50 = 0 := s.state.regs 0
  cases o with
  | none =>
    have br : (Cond.eq 63 50).Holds y := f.trans l.symm
    have ok : Arg.Safe w y [.const 61 0] := by simp [Arg.Safe,Arg.safe,Arg.value]
    exact ⟨_,_,(Segment.assign ok).yes _ br,s.state.mem.trans (show N = b.mem from e).symm,rfl,le_rfl⟩
  | some a =>
    have br : ¬(Cond.eq 63 50).Holds y := by
      change y.regs 63 ≠ y.regs 50
      rw [f,l]; exact one_ne_zero
    obtain ⟨ok,loc⟩ := s.init hv hw
    have pr : Project q (LinkPath.load y).mem N key d S B (some a) := by rw [s.mem]; exact e
    obtain ⟨x,t,run,le,mem,flag⟩ := LinkProject.execute loc hv (by rw [s.mem]; exact hm) pr
    obtain ⟨z,u,hs⟩ := LinkPath.work s hw hy ok LinkProject.project_good run
    have cost := WalkReach.charge_eq d
    refine ⟨z,_,u.no _ br,hs.state.mem.trans mem,(hs.state.regs 11).trans flag,?_⟩
    simp only [projection,checkMeter,show LinkPath.args.length = 18 from rfl] at *
    omega

theorem drive (h : At Q pc (witness.code pc)) (k : MaskLoad.Setup q M key d)
    (hp : p ≤ 2*q) (hw : width q ≤ w) (hy : y.Bounded w)
    (s : Ready y (config d q p true) (entry M p j))
    (e : GateResident.Witness q M N key d W C L T p B j) :
    ∃ z n, Runs w Q ⟨pc,y⟩ ⟨pc+witness.size,z⟩ n ∧
      z.mem = N ∧ z.regs 61 = (d.witness W (diff L C) T p B j).val.toNat ∧
      n ≤ 20*GateMachine.fee d W (diff L C) T p B j + 2 := by
  obtain ⟨start,last⟩ := Segment.split (A := LinkPath.path true) (B := finish) h
  have hj : Fits w j := (s.state.bounded hy).1 9
  obtain ⟨P,e₁,e₂⟩ := CutControl.gate k hp hw hj e
  obtain ⟨a,t,b,run,s',eq,words,flag,le⟩ :=
    LinkPath.drive start k.hd k.hv hp hw le_rfl hy s k.hm e₁
  subst P
  obtain ⟨z,n,m,mem,v,l⟩ := return_run s' k.hv hw (run.bounded hy) words flag e₂
  have result := e.result
  have cost := CutControl.witness_fee d W (diff L C) T p B j
  change LinkPath.pathFee d W (diff L C) T zero p j true +
    projection d (diff L C) B (d.side W (diff L C) T zero p j).val ≤ _ at cost
  refine ⟨z,_,?_,mem,by rw [result]; exact v,show t+n ≤ _ by omega⟩
  change Runs _ _ _ ⟨pc+((LinkPath.path true).size+finish.size),z⟩ _
  rw [← Nat.add_assoc]
  exact run.trans (m last)

theorem execute (k : MaskLoad.Setup q M key d) (hp : p ≤ 2*q) (hw : width q ≤ w)
    (hy : y.Bounded w) (s : Ready y (config d q p true) (entry M p j))
    (e : GateResident.Witness q M N key d W C L T p B j) :
    ∃ z n, Runs w program ⟨0,y⟩ ⟨0+witness.size,z⟩ n ∧ z.mem = N ∧
      step w program ⟨0+witness.size,z⟩ =
        .halt (d.witness W (diff L C) T p B j).val.toNat ∧
      n+1 ≤ 20*GateMachine.fee d W (diff L C) T p B j + 3 := by
  have h : At program 0 (witness.code 0 ++ [.halt 61]) := At.whole _
  obtain ⟨z,n,run,mem,flag,le⟩ := drive h.left k hp hw hy s e
  have last := h.right.single
  rw [witness.length] at last
  exact ⟨z,n,run,mem,(step_halt (s := ⟨0+witness.size,z⟩) last).trans
    (congrArg Outcome.halt flag),by omega⟩

end DFVS.Flat.LinkWitness
