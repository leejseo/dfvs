import BackDescent

/-! # Constructing the archive just once for all budgets -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Layout Segment At)
open Relocate (Code)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
open Restoration (base)
variable {V : Type} {d : Indexed.Data V} {q k n m len pc K : ℕ}
    {key : V → ℕ} {x y z : Data R} {M N T A : Mem} {W : Mask V} {L : List V}

theorem archiveRun [DecidableEq V] (s : Setup x q k d.vs.length d.es.length L.length K)
    (mem : x.mem = pair (width q) M A) (hm : Words (width q) M) (hv : d.vol ≤ q)
    (hl : L.length ≤ q) (a : Restoration.Archive q key d L M N) :
    ∃ y t, archive.RunsTo (width q+1) x y t ∧
      y.mem = pair (width q) N A ∧ Setup y q k d.vs.length d.es.length L.length K ∧
      t ≤ 2*Restoration.archiveTime d L+24 := by
  cases a with
  | empty _ =>
    have eq : (Cond.eq 53 60).Holds x := s.size.trans s.zero.symm
    exact ⟨_,_,(idle _ _).yes _ eq,mem,s,by omega⟩
  | @save M B T N v L a w g =>
    have ne : ¬(Cond.eq 53 60).Holds x := by
      change x.regs 53 ≠ x.regs 60
      rw [s.size,s.zero,List.length_cons]; omega
    obtain ⟨z,r,m,b,t,h⟩ := seedCopy s mem hm hv a
    obtain ⟨u,l,e,f,hw⟩ := header b m h hv w t
    obtain ⟨y,n,dn,j,yh,fee⟩ := saveGraphs f e hw hv hl g
    refine ⟨y,_,((r.seq l).seq dn).no _ ne,j,yh,?_⟩
    rw [Restoration.archiveTime,
      show Restoration.seedTime d (v::L) = 12*d.es.length+4 from rfl]
    omega

def prepare :=
  ((((Segment.assignments constants).seq reset).seq listing).seq
    (Segment.assignments saveLength)).seq archive

theorem prepare_good : prepare.Good :=
  ((((Segment.assignments_good _).seq reset_good).seq listing_good).seq
    (Segment.assignments_good _)).seq archive_fixed

def fixedCost [DecidableEq V] (d : Indexed.Data V) (W : Mask V) :=
  5*d.vs.length+2+Reinsert.listTime d W+Restoration.archiveTime d (d.list W).val

theorem prepared [DecidableEq V] {U : Mem} (s : Input x q k d.vs.length d.es.length K)
    (mem : x.mem = pair (width q) M A) (hm : Words (width q) M) (hv : d.vol ≤ q)
    (cl : Restoration.Cleared q M U key d)
    (ex : Reinsert.Extracted (width q) U T key d W (8*q) (7*q) (10*q))
    (ht : Words (width q) T) (a : Restoration.Archive q key d (d.list W).val T N) :
    ∃ y t, prepare.RunsTo (width q+1) x y t ∧ y.mem = pair (width q) N A ∧
      Setup y q k d.vs.length d.es.length (d.list W).val.length K ∧
      t ≤ 2*fixedCost d W+70 := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hl : (d.list W).val.length ≤ q := by
    rw [Indexed.Data.val_list]
    unfold Indexed.Data.vol at hv
    exact (List.length_filter_le _ _).trans (by omega)
  obtain ⟨_,h,c,e⟩ := init s hv
  obtain ⟨_,r,m,b⟩ := clear c (e.trans mem) hm hv cl
  obtain ⟨_,u,l,j,len⟩ := extract b m cl.words hv ex
  obtain ⟨_,go,g,f⟩ := save j hq len hl
  obtain ⟨y,t,o,out,dst,le⟩ := archiveRun f (g.trans l) ht hv hl a
  exact ⟨y,_,(((h.seq r).seq u).seq go).seq o,out,dst,by unfold fixedCost; omega⟩

end DFVS.Flat.Back
