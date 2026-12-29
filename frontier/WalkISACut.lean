import WalkISARead
import WalkISABatch

/-! # Cut requests and the two updates on the resident state -/
namespace DFVS.Flat.ResidentISA
open Cslib.WordRAM
open Link (Arg Segment Layout)
open Slots (width Words BankAt)
open Indexed (Mask zero)
open Induce (Mem)

variable {V : Type} [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ} {W C S U : Mask V}
  {y z : Data 108} {q w p j : ℕ} {M N : Mem} {o : Option (Mask V)}

variable [Fintype V]

theorem cut_paid (a : CutRequest y d q p j) (k : MaskLoad.Setup q y.mem key d)
    (hp : p ≤ q) (hw : width q ≤ w) (hy : y.Bounded w)
    (hW : BankAt y.mem key W (14*q)) (hC : BankAt y.mem key C (20*q))
    (hU : BankAt y.mem key U (21*q)) (hS : BankAt y.mem key S (22*q))
    (e : Pool.Computed q y.mem N key d W C S U p j) :
    ∃ z t, cut.RunsTo w y z t ∧ t+2 ≤ 86*CutLoad.charge d W C S U p j ∧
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
  have link := LinkStage.cost_eq d C
  unfold LinkPath.pathFee at le
  omega

end DFVS.Flat.ResidentISA

namespace DFVS.Flat.WalkISA
open Slots (width Words BankAt)
open Indexed (Mask)
open Induce (Mem)
open WalkState (Held Updated)
open MaskLoad (Setup)
variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ}
  {W C L U : Mask V} {q h b k j : ℕ} {M N : Mem}

def cut (k j : ℕ) : Job := {kind:=.remove,rank:=j,arg:=k}

theorem remove (s : Setup q M key d) (hb : b ≤ q)
    (w : BankAt M key W (14*q)) (st : Held q M key (C,U)) (l : BankAt M key L (22*q))
    (hk : k ≤ b) (j : ℕ) :
    ∃ R N, CutLoad.Chosen q M R key d W C L U k j ∧
      Updated q R N key d (C,U) L (d.chooseCut W C L U k j).val ∧
      Acts q h b d M N (cut k j) (86*CutLoad.charge d W C L U k j + retireTime d) := by
  have := Nat.le_mul_of_pos_left q s.hq
  obtain ⟨R,r⟩ := Pool.execute s.hd s.hn s.hv (hk.trans hb) s.hm s.hg W C L U j
  have t := CutLoad.choose s w st.deleted st.active l r
  have keep := t.keep.sub (s:=20*q) (t:=23*q) (by unfold Slots.stride; omega) (by omega)
  have st' := st.frame s.hn (keep.sub le_rfl (by omega))
  have block := l.frame s.hn.lt (keep.sub (by omega) (by omega))
  obtain ⟨N,u,g⟩ := update s.hd s.hn s.hv r.words r.graph st' r.result block
  refine ⟨R,N,t,u,?_⟩
  intro width y hw hy eq a
  subst M
  obtain ⟨v,n,go,le,m,f⟩ := ResidentISA.cut_paid (p:=k) (j:=j)
    ⟨a.toHeader,a.arg,a.rank⟩ s (hk.trans hb) (narrow hw) hy w st.deleted st.active l r
  have one := ((NetMasks.room s.hq).mono (narrow hw)).of_le
    (show 1 ≤ _ by have := s.hq; omega)
  obtain ⟨x,t,m'⟩ := ResidentISA.close (r:=false) one go f
  obtain ⟨z,e,b⟩ := g (a.toHeader.frame t.frame) (narrow hw)
    ((t.trace (Link.At.whole _)).bounded hy) (m'.trans m)
  dsimp only at le
  exact ⟨z,_,t.trace.seq e.trace,b,by omega⟩

end DFVS.Flat.WalkISA
