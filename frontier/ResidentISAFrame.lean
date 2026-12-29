import ResidentISA

/-! # Archive, release and rejected-request segments -/
namespace DFVS.Flat.ResidentISA
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (width Words)
open Indexed (Mask)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {C : Mask V}
  {y z u : Data 108} {q w : ℕ} {N : Mem}

theorem archive_run (a : Header y d q) (hv : d.vol ≤ q)
    (hm : Words (width q) y.mem) (hw : width q ≤ w) (hy : y.Bounded w)
    (e : CutLoad.Archive q y.mem N key d C) :
    ∃ z t, archive.RunsTo w y z t ∧ t ≤ 136+4*LinkStage.cost d C ∧
      z.mem = N ∧ Keep y z ∧ z.regs 105 = (d.isolate C).val.es.length ∧ Words (width q) z.mem := by
  obtain ⟨ok,loc⟩ := a.init hv hw rfl a.arcs
  obtain ⟨x,t,r,l,m,f,wm⟩ := LinkStage.archive_run loc hv hm e
  obtain ⟨z,g,u,q,k⟩ := worker_run LinkStage.archive_good ok hw hy r
  have eq := u.trans m
  exact ⟨z,_,g,by omega,eq,q,k.trans f,eq.symm ▸ wm⟩

theorem restore_run (a : Header y d q) (hv : d.vol ≤ q)
    (hm : Words (width q) y.mem) (hw : width q ≤ w) (hy : y.Bounded w)
    (e : CutStage.Closed q y.mem N key d) :
    ∃ z, restore.RunsTo w y z (52+4*CutStage.moveCost d) ∧ z.mem = N ∧ Keep y z := by
  obtain ⟨ok,loc⟩ := a.init hv hw rfl a.arcs
  obtain ⟨x,r,m,_⟩ := LinkStage.restore_run loc hv hm e.trace
  obtain ⟨z,g,u,f,_⟩ := worker_run LinkStage.restore_good ok hw hy r
  rw [show 24+2*(14+2*CutStage.moveCost d) = 52+4*CutStage.moveCost d by omega] at g
  exact ⟨z,g,u.trans m,f⟩

theorem returned [DecidableEq V] {r : Fin 108} {D : Indexed.Data V} {o : Option (Mask V)}
    (a : Header y d q) (hv : D.vol ≤ q) (hm : Words (width q) y.mem)
    (hw : width q ≤ w) (hy : y.Bounded w) (n : D.vs.length = d.vs.length)
    (m : y.regs r = D.es.length) (e : Pool.Finish q y.mem N key D o) :
    ∃ z t, (worker r (LinkStage.finish o.isSome)).RunsTo w y z t ∧
      t ≤ 122+4*(Pool.finishMeter D o).ram ∧ z.mem = N ∧ Keep y z := by
  obtain ⟨ok,loc⟩ := a.init hv hw n m
  obtain ⟨x,t,g,l,f⟩ := LinkStage.finish_run loc hv hm e
  obtain ⟨z,r,u,k,_⟩ := worker_run (LinkStage.finish_good _) ok hw hy g
  exact ⟨z,_,r,by omega,u.trans f,k⟩

end DFVS.Flat.ResidentISA
