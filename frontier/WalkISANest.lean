import WalkISABatch

/-! # The successive subset indices of a ticket -/
namespace DFVS.Flat.WalkISA
open RamTicket Finset
open Slots (width Words)
open Indexed (Mask Code)
open Induce (Mem)
open ThinNest (bank rank)
variable {V : Type} [DecidableEq V] [Fintype V] {M N : Mem}
  {key : V → ℕ} {q h b i : ℕ} {p : Profile h b} {t : Meta p} {d : Indexed.Data V}
  {W : Mask V} {r : p.Masks}

def thinning (i s j : ℕ) : Job :=
  { kind := if i = 0 then .thinRoot else .thinNext, size := s, rank := j }

def chain (t : Meta p) (r : p.Masks) : ℕ → List Job
  | 0 => []
  | i+1 =>
    if hi : i < t.L-1 then chain t r i ++ [thinning i (t.cnt (i+1)).val (rank t r i hi)] else []

omit [Fintype V] in
theorem thinned {s j : ℕ} (hv : d.vol ≤ q) (hm : Words (width q) M)
    (hs : s ≤ h) (hj : Fits h b (j+1))
    (e : ThinCounter.Computed q M N key d W (bank q i) h s j) :
    Acts q h b d M N (thinning i s j) (199+4*ThinCounter.cost d W s j) := by
  intro w y hw hy m a
  subst M
  have fit := digits hw (p:=s) (by omega) hj
  by_cases hi : i = 0
  · rw [bank,if_pos hi] at e
    obtain ⟨z,n,g,u,l⟩ := thin_run (s:=s) (j:=j) (src:=14) le_rfl a.toHeader hv hm a.size a.rank fit hy e
    exact ⟨z,n,by simpa only [thinning,if_pos hi,Kind.block] using g.trace,u,by omega⟩
  · rw [bank,if_neg hi] at e
    obtain ⟨z,n,g,u,l⟩ := thin_run (s:=s) (j:=j) (src:=7) (by decide) a.toHeader hv hm a.size a.rank fit hy e
    exact ⟨z,n,by simpa only [thinning,if_neg hi,Kind.block] using g.trace,u,by omega⟩

omit [Fintype V] in
theorem shrink (hv : d.vol ≤ q) (hm : Words (width q) M)
    (hs : (d.card W).val ≤ h) (e : ThinNest.Trace t d W r q key M N i) :
    Batch q h b d M N (chain t r i) (200*ThinNest.cost t d W r i) ∧
      Words (width q) N ∧ (d.card (d.nested t W r i).val).val ≤ h := by
  induction e with
  | start => exact ⟨Batch.skip,hm,hs⟩
  | @next P N i hi prev step ih =>
    obtain ⟨a,w,m⟩ := ih
    have size : (t.cnt (i+1)).val ≤ h := by rw [t.cnt_val]; exact mask_size p _
    have fit : Fits h b (rank t r i hi+1) :=
      (mask_fits p i).down (r ⟨i,mem_range.mpr (by rw [← t.levels_eq]; exact hi)⟩).isLt
    have calls := a.seq (Batch.step (thinned hv w size fit step))
    rw [chain,dif_pos hi,ThinNest.cost,dif_pos hi,Indexed.Data.nested,dif_pos hi,Code.val_bind,Code.val_bind]
    refine ⟨calls.mono ?_,step.words,step.small⟩
    simp only [if_pos m]; omega

end DFVS.Flat.WalkISA
