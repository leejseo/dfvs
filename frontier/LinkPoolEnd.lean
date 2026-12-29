import LinkArchive

/-! # Finalizing an absent or successful cut in the answer bank -/
namespace DFVS.Flat.LinkStage
open Cslib.WordRAM
open Link (Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open LinkGate (high low Addr)
open LinkProject (copy copy_good copyTime)
open Pivot (base)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {o : Option (Mask V)}
  {q k j : ℕ} {y z : Data 48} {N : Mem}

def clear := LinkExtract.clear.seq (copy (high 6) (low 0))
def output := LinkPath.boundary.seq (copy (high 0) (low 0))
def finish (ok : Bool) := if ok then output else clear

theorem finish_good (ok : Bool) : (finish ok).Good := by
  cases ok
  · exact LinkExtract.clear_good.seq (copy_good _ _)
  · exact LinkPath.boundary_good.seq (copy_good _ _)

theorem finish_run [DecidableEq V] (s : Loc y d q k j) (hv : d.vol ≤ q)
    (hm : Words (width q) y.mem) (e : Pool.Finish q y.mem N key d o) :
    ∃ z t, (finish o.isSome).RunsTo (width q) y z t ∧
      t ≤ 49+2*(Pool.finishMeter d o).ram ∧ z.mem = N := by
  obtain ⟨P,b,c⟩ := e.trace
  cases o with
  | none =>
    have h : SccReset.Cleared (width q) q (base q) y.mem P key d := b
    obtain ⟨x,g,l,rfl⟩ := LinkExtract.clear_run s hv hm h
    obtain ⟨z,r,_,_,m⟩ := LinkProject.scatter (s := high 6) (t := low 0)
      (A := Pool.answer d none) (key := key) (N := N) l hv h.words
      (by simp [high,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega)
      (by simpa [Pool.before,low,high,Addr.atQ] using c)
    exact ⟨z,_,g.seq r,by simp only [Pool.finishMeter,copyTime]; omega,m⟩
  | some a =>
    have h : ExactBoundary.Done q key d y.mem P a := b
    obtain ⟨x,g,l,rfl⟩ := LinkPath.boundary_run s hv hm h
    obtain ⟨z,r,_,_,m⟩ := LinkProject.scatter (s := high 0) (t := low 0)
      (A := Pool.answer d (some a)) (key := key) (N := N) l hv h.words
      (by simp [high,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega)
      (by simpa [Pool.before,low,high,Addr.atQ] using c)
    exact ⟨z,_,g.seq r,by simp only [Pool.finishMeter,copyTime,CutPath.boundaryCost,LinkGate.cost]; omega,m⟩

end DFVS.Flat.LinkStage
