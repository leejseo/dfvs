import ResidentISACut

/-! # A completed resident separator request -/
namespace DFVS.Flat.ResidentISA
open Cslib.WordRAM
open Link (Arg Segment Layout)
open Slots (width Words BankAt)
open Indexed (Mask zero)
open Induce (Mem)

def clearFlag : List (Arg 108) := [.const 107 0]

def returnCut := (Segment.assignments clearFlag).seq
    (Segment.choose (.eq 106 107) (worker 105 (LinkStage.finish false))
      (worker 105 (LinkStage.finish true)))

def cut := ((archive.seq path).seq returnCut).seq restore

theorem returnCut_good : returnCut.Good :=
  (Segment.assignments_good _).seq (Segment.Good.choose _
    (worker_good _ (LinkStage.finish_good _)) (worker_good _ (LinkStage.finish_good _)))

theorem cut_good : cut.Good :=
  ((archive_good.seq path_good).seq returnCut_good).seq restore_good

variable {V : Type} [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ} {W C S U : Mask V}
  {y z : Data 108} {q w p j : ℕ} {M N : Mem} {o : Option (Mask V)}

theorem finish_run (a : Header y d q)
    (k : y.regs 105 = (d.isolate C).val.es.length) (flag : y.regs 106 = o.isSome.toNat)
    (hv : d.vol ≤ q) (hm : Words (width q) y.mem) (hw : width q ≤ w) (hy : y.Bounded w)
    (e : Pool.Finish q y.mem N key (d.isolate C).val o) :
    ∃ z t, returnCut.RunsTo w y z t ∧
      t ≤ 125+4*(Pool.finishMeter (d.isolate C).val o).ram ∧
      z.mem = N ∧ Keep y z ∧ Words (width q) z.mem := by
  let x := Arg.eval y clearFlag
  have go : (Segment.assignments clearFlag).RunsTo w y x 1 := Segment.assign (by
    simp [clearFlag,Arg.Safe,Arg.safe,Arg.value])
  have hx : x.Bounded w := (go (Link.At.whole _)).bounded hy
  have f : Keep y x := by
    intro i hi
    exact Function.update_of_ne (show i ≠ 107 by unfold saved at hi; omega) 0 y.regs
  have n : (d.isolate C).val.vs.length = d.vs.length := by rw [Indexed.Data.val_isolate]
  obtain ⟨z,t,r,l,m,g⟩ := returned (a.frame f) ((d.isolate_vol C).trans hv) hm hw hx n
    (r := 105) k e
  have wz : Words (width q) z.mem := m.symm ▸ e.words
  cases ho : o.isSome with
  | false =>
    rw [ho] at r flag
    have br : (Cond.eq 106 107).Holds x := flag
    exact ⟨z,_,go.seq (r.yes _ br),by omega,m,f.trans g,wz⟩
  | true =>
    rw [ho] at r flag
    have br : ¬(Cond.eq 106 107).Holds x := by
      change y.regs 106 ≠ 0
      rw [flag]; exact one_ne_zero
    exact ⟨z,_,go.seq (r.no _ br),by omega,m,f.trans g,wz⟩

variable [Fintype V]

theorem cut_run (a : CutRequest y d q p j) (k : MaskLoad.Setup q y.mem key d)
    (hp : p ≤ q) (hw : width q ≤ w) (hy : y.Bounded w)
    (hW : BankAt y.mem key W (14*q)) (hC : BankAt y.mem key C (20*q))
    (hU : BankAt y.mem key U (21*q)) (hS : BankAt y.mem key S (22*q))
    (e : Pool.Computed q y.mem N key d W C S U p j) :
    ∃ z t, cut.RunsTo w y z t ∧ t+2 ≤ 2580*(d.chooseCut W C S U p j).time ∧
      z.mem = N ∧ Keep y z := by
  obtain ⟨X,Y,P,f,b,ans,back⟩ := CutControl.cut k hp hw (a.ticket ▸ hy.1 103) hW hC hU hS e
  obtain ⟨x,u,r,l,rfl,fx,m,mx⟩ := archive_run a.toHeader k.hv k.hm hw hy f
  have hx := (r (Link.At.whole _)).bounded hy
  obtain ⟨v,t,g,le,rfl,fv,mv,iso,flag⟩ :=
    path_run (a.frame fx) m k.hd k.hv mx hw hx hp b
  have hz := (g (Link.At.whole _)).bounded hx
  have c := a.toHeader.frame (fx.trans fv)
  obtain ⟨o,n,finish,lf,rfl,ff,wo⟩ := finish_run c iso flag k.hv mv hw hz ans
  have ho := (finish (Link.At.whole _)).bounded hz
  obtain ⟨z,done,mz,fz⟩ := restore_run (c.frame ff) k.hv wo hw ho back
  refine ⟨z,_,((r.seq g).seq finish).seq done,?_,mz,((fx.trans fv).trans ff).trans fz⟩
  have paid := CutControl.cut_fee d W C S U p j
  have total := CutLoad.charge_le k.hd W C S U p j
  have link := LinkStage.cost_eq d C
  unfold LinkPath.pathFee at le
  omega

end DFVS.Flat.ResidentISA
