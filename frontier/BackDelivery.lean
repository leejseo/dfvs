import BackInsert
import BackScatter

/-! # Finishing an insertion by a conditional copy -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
open Restoration (other flag)
variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
    {q k h len i j b : ℕ} {key : V → ℕ} {v : V} {x : Data R}
    {M N A : Mem} {X W : Mask V}

def empty := Segment.assignments ([] : List (Arg R))

def copyFromSaved : List (Arg R) := [.const 17 5,.bin .mul 17 17 48,.copy 18 58]

def deliver := Segment.choose (.eq 47 60) empty
  ((Segment.assignments copyFromSaved).seq copy)

theorem deliver_good : deliver.Good := .choose _ (Segment.assignments_good _)
  ((Segment.assignments_good _).seq copy_good)

theorem idle (x : Data R) (w : ℕ) : empty.RunsTo w x x 0 := Segment.assign (args:=[]) trivial

theorem resume_words (r : Accumulator.Resume q key d W h j b M N) (hb : b ≠ 1) :
    Words (width q) N := by
  obtain ⟨T,_,_,_,_,ready,go,_⟩ := r.measured hb
  have ho : Fits (width q) 1 := fits_one (by unfold width; omega)
  exact (go.bounded (SubsetLoop.bounded ready.words ho ready.fits (.refl _))
    (Nat.zero_le _)).1.2

theorem delivery (c : Cursor x q k d.vs.length len j i h)
    (mem : x.mem = pair (width q) M A) (hv : d.vol ≤ q) (hw : Words (width q) M)
    (hh : h = 0 ∨ h = q ∨ h = 2*q) (miss : flag d X v j ≠ 1)
    (bit : x.regs 47 = Accumulator.flag (Restoration.insert d X v j).1)
    (a : Restoration.Delivery q (other q h) M N key d X v j) :
    ∃ z t, deliver.RunsTo (width q+1) x z t ∧ z.mem = pair (width q) N A ∧
      z.regs 47 = Accumulator.flag (Restoration.insert d X v j).1 ∧ Keep x z ∧
      t ≤ 2*Restoration.deliverTime d+18 := by
  rw [Restoration.Delivery,if_neg miss] at a
  cases e : (Restoration.insert d X v j).1 <;> rw [e] at bit a
  · change N = M at a
    subst N
    have eq : (Cond.eq 47 60).Holds x := bit.trans c.zero.symm
    exact ⟨_,_,(idle _ _).yes _ eq,mem,bit,fun _ _ => rfl,by omega⟩
  · have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
    have hi := (WorkTransfer.room hq).mono (Nat.le_succ _)
    have neq : ¬(Cond.eq 47 60).Holds x := by
      change x.regs 47 ≠ x.regs 60
      rw [bit,c.zero]; exact Nat.one_ne_zero
    have ok : Arg.Safe (width q+1) x copyFromSaved := by
      simp [Arg.Safe,Arg.safe,Arg.assign,Arg.value,Arg.dest,Function.update,copyFromSaved,c.cap]
      exact ⟨hi.of_le (by omega),hi.of_le (by omega)⟩
    have f : Keep x (Arg.eval x copyFromSaved) := Keep.assign (by decide)
    have s : (Arg.eval x copyFromSaved).regs 17 = 5*q := by
      simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,Function.update,copyFromSaved,c.cap]
    have hg := (Restoration.other_range hq hh).2.1
    obtain ⟨z,r,m,v,u⟩ := scatter (c.frame f).toInfo ((Arg.mem _ _).trans mem) hv hw
      s c.dest (by omega) (by omega) a
    refine ⟨_,_,((Segment.assign ok).seq r).no _ neq,m,v,f.trans u,?_⟩
    rw [show copyFromSaved.length = 3 from rfl]
    omega

end DFVS.Flat.Back
