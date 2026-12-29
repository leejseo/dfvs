import WalkISAArchive

/-! # Running the cycle test between deletion and restoration of the edges -/
namespace DFVS.Flat.WalkCheck
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open Induce (Mem)
open ResidentISA (Header worker worker_good worker_run)
variable {V : Type} [DecidableEq V] [Fintype V] {d : Indexed.Data V}
  {key : V → ℕ} {X : Mask V} {M N : Mem}
  {x y : Data 48} {q k j w a : ℕ} {v : Data 108}

def params : List (Arg 48) := [
  .copy 18 26,.copy 19 27,.copy 20 28,.copy 21 29,.copy 22 30,
  .copy 23 31,.copy 24 32,.copy 25 33]

def pivot := (Segment.assignments params).seq LinkPivot.pivot

theorem pivot_good : pivot.Good :=
  (Segment.assignments_good _).seq LinkPivot.good

theorem pivot_run (s : Loc y d q k j) (hd : d.Valid) (hv : d.vol ≤ q)
    (hm : Words (width q) y.mem) (e : Pivot.Computed q y.mem N key d) :
    ∃ z t, pivot.RunsTo (width q) y z t ∧ t ≤ 8+LinkPivot.cost d ∧ z.mem = N ∧
      z.regs 9 = PivotScan.encode key (d.pivot Indexed.zero).val := by
  have u : LinkPivot.Params (Arg.eval y params) d q k :=
    ⟨s.budget,s.volume,s.diag,s.size,s.endpos,s.arcpos,s.exponent,s.ctrl⟩
  have ok : Arg.Safe (width q) y params := by simp [Arg.Safe,Arg.safe,params]
  obtain ⟨z,t,g,l,_,eq,out⟩ := LinkPivot.simulate u hd hv hm e
  exact ⟨z,_,(Segment.assign ok).seq g,Nat.add_le_add_left l 8,eq,out⟩

def test := LinkPorts.exec (by decide : 48+2 ≤ 108)
    (ResidentISA.workerArgs 105) pivot 9 104

def cycles := ((worker 96 archive).seq test).seq (worker 96 restore)

theorem test_good : test.Good := LinkPorts.exec_good _ _ pivot_good _ _

theorem cycles_good : cycles.Good :=
  ((worker_good _ archive_good).seq test_good).seq (worker_good _ restore_good)

def fixedCost (d : Indexed.Data V) (X : Mask V) :=
  24+2*cost d X+(24+2*(8+LinkPivot.cost (d.isolate X).val))+
    (24+2*(14+2*CutStage.moveCost d))

theorem cycle_run (s : Header v d q) (hd : d.Valid) (hv : d.vol ≤ q)
    (hw : width q ≤ w) (hy : v.Bounded w)
    (e : CheckCycle.Tested q 0 v.mem N key d X) :
    ∃ z n, cycles.RunsTo w v z n ∧ n ≤ fixedCost d X ∧ z.mem = N ∧
      z.regs 104 = CheckCycle.word key d X ∧ z.regs 100 = v.regs 100 := by
  obtain ⟨A,B,C,P,f,b,c,p,r⟩ := e.trace
  obtain ⟨ok,h⟩ := s.init hv hw rfl s.arcs
  obtain ⟨x,go,m,sz,wc⟩ := archive_run h hv f b c
  obtain ⟨l,g,eq,fr,key₀⟩ := worker_run archive_good ok hw hy go
  have hl := (g (Link.At.whole _)).bounded hy
  have h₁ : l.mem = C := eq.trans m
  rw [← h₁] at p
  have le := (d.isolate_vol X).trans hv
  have ve : (d.isolate X).val.vs.length = d.vs.length := by rw [Indexed.Data.val_isolate]
  obtain ⟨o₁,g₁⟩ := (s.frame fr).init le hw ve (key₀.trans sz)
  obtain ⟨u,n,rf,ll,um,v₀⟩ := pivot_run g₁ (hd.isolate X) le (h₁.symm ▸ wc) p
  obtain ⟨t,tg,val,pM,away⟩ := LinkPorts.enter (off:=50)
    (by decide : 48+2 ≤ 108) (by decide) (by simp [ResidentISA.workerArgs,Arg.dest])
    pivot_good o₁ hl rfl hw rf 9 104
  have bound := (tg (Link.At.whole _)).bounded hl
  rw [Link.ticks,show (ResidentISA.workerArgs 105).length = 20 from rfl] at tg
  have h₂ : t.mem = P := pM.trans um
  rw [← h₂] at r
  have k := s.frame fr
  have a (i : Fin 108) (g : 94 ≤ i.val ∧ i.val ≤ 100) := away i (by omega) (by omega)
  have s' : Header t d q := ⟨(a 94 (by decide)).trans k.volume,(a 95 (by decide)).trans k.vertices,
    (a 96 (by decide)).trans k.arcs,(a 97 (by decide)).trans k.exponent,
    (a 98 (by decide)).trans k.ctrl⟩
  obtain ⟨ok',h'⟩ := s'.init hv hw rfl s'.arcs
  obtain ⟨d',gt,mt,_⟩ := restore_run h' hv (show Words (width q) t.mem from h₂.symm ▸ p.words) r
  obtain ⟨z,rz,mz,fz,_⟩ := worker_run restore_good ok' hw bound gt
  unfold ResidentISA.Keep ResidentISA.saved at fz fr
  exact ⟨z,_,(g.seq tg).seq rz,by unfold fixedCost; omega,mz.trans mt,
    (fz 104 (by decide)).trans (val.trans v₀),
    (fz 100 (by decide)).trans ((a 100 (by decide)).trans (fr 100 (by decide)))⟩

end DFVS.Flat.WalkCheck
