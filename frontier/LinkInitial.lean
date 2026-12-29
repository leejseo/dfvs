import LinkKeys

/-! # From the list endpoint to the carry registers -/
namespace DFVS.Flat.LinkCarry
open Cslib.WordRAM
open Link (Arg Segment)
open LinkTrial (Input Header prepare)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask)
variable {V : Type} {d : Indexed.Data V} {q i j g r : ℕ} {M N A : Mem}
    {x y : Data 48} {key : V → ℕ} {W : Mask V}

def startArgs : List (Arg 48) := [
  .const 38 0,.const 39 1,.const 40 4,.bin .mul 40 40 21,.copy 41 37,
  .copy 42 40,.const 43 0,.const 44 0,.const 45 0,.const 46 0,.const 47 0]

theorem registers (h : Header y d q i g j) (mem : y.mem = pair (width q) M A)
    (hv : d.vol ≤ q) (endptr : y.regs 37 = 4*q+r) (hr : Fits (width q) (4*q+r))
    (hw : Words (width q) M) (ha : Words (width q) A)
    (hg : WorkTransfer.Source q i M key d) :
    ∃ z, (Segment.assignments startArgs).RunsTo (width q+1) y z 11 ∧
      Live q i g j d key (SubsetLoop.entry M (4*q) r) z A 0 := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hb := (WorkTransfer.room hq).mono (Nat.le_succ _)
  have ok : Arg.Safe (width q+1) y startArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,startArgs,Function.update,h.cap]
    repeat' first | constructor | exact hb.of_le (by omega)
  have k : Header (Arg.eval y startArgs) d q i g j := by
    have keep (a : Fin 48) (l : a.val ≤ 30) :
        (Arg.eval y startArgs).regs a = y.regs a := by
      apply Arg.away
      simp [startArgs,Arg.dest]
      omega
    constructor <;> rw [keep _ (by decide)] <;>
      first | exact h.cap | exact h.verts | exact h.arcs | exact h.src | exact h.bits |
        exact h.mask | exact h.budget | exact h.result | exact h.diag | exact h.stop
  refine ⟨_,Segment.assign ok,Live.rebuild k ?_ rfl ha ?_ hg ?_ rfl⟩
  · rw [Arg.mem,mem]; rfl
  · exact SubsetLoop.bounded hw (fits_one (by unfold width; omega)) hr (.refl _)
  · intro u
    fin_cases u <;> simp [layout,Arg.eval,Arg.assign,Arg.value,Arg.dest,startArgs,Function.update,
      SubsetLoop.entry,SubsetLoop.atPC,SubsetLoop.regs,h.cap,endptr]

def initial := ((Segment.assignments prepare).seq extract).seq (Segment.assignments startArgs)

theorem initial_good : initial.Good :=
  ((Segment.assignments_good _).seq extract_good).seq (Segment.assignments_good _)

theorem initSize : initial.size = 82 := rfl

end DFVS.Flat.LinkCarry
