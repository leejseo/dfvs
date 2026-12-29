import WalkPaintData

/-! # Calling the color-table routine at the end of the label scan -/
namespace DFVS.Flat.WalkISA.PaintLoop
open Cslib.WordRAM
open Link (Arg Segment)
open TicketPatch (R localWidth joint)
open Induce (Mem)
open Indexed (Mask)
open Slots (width Words)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W X : Mask V} {q K h b c : ℕ}
  {M N T D : Mem} {y z : Data R} {G : Segment R}

variable {p : Profile h b} {u : p.Ticket} {x : Data R} {n m : ℕ}

variable {s r i j a : ℕ} {f : Fin s → Fin r}

open WalkCalls (Node)
def args : List (Arg R) := [.copy 269 288,.copy 270 294,.const 271 0,.copy 272 291]
def transfer := (Segment.assignments args).seq (dispatch .color)

theorem transfer_good : transfer.Good :=
  (Segment.assignments_good _).seq (dispatch_good _)

theorem send (v : Live q K T M D d p u y) (node : Node h b i)
    (lev : y.regs 288 = i) (first : y.regs 291 = node.a) (sz : y.regs 294 = node.size)
    (act : Acts q h b d M N (color node) n) :
    ∃ z t, transfer.RunsTo (localWidth q K+2) y z t ∧ t ≤ 112+2*n ∧
      Live q K T N D d p u z ∧ Away y z := by
  have ok : Arg.Safe (localWidth q K+2) y args :=
    ⟨trivial,trivial,Nat.two_pow_pos _,trivial,trivial⟩
  let r := Segment.assign ok
  have k : Away y (Arg.eval y args) := by
    intro i e
    apply Arg.away
    simp [args,Arg.dest,Fin.ext_iff,TicketPatch.R]
    unfold kept at e; omega
  have w := v.same r (Arg.mem ..) k.safe
  have ready : DataAt (color node) (Arg.eval y args) := ⟨lev,sz,rfl,first⟩
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) v.frame.hv
  have sm : Fits (localWidth q K) h :=
    ((NetMasks.room hq).mono (fits q K)).of_le (v.frame.hq.trans (by omega))
  have small : Small (localWidth q K) (color node) :=
    ⟨sm.of_le node.fields.2.2.1.le,sm.of_le node.fields.2.2.2,
      Nat.two_pow_pos _,sm.of_le node.fields.2.1⟩
  obtain ⟨z,t,g,l,f,a⟩ := w.dispatch ready small act
  refine ⟨z,_,r.seq g,?_,f,k.trans a⟩
  rw [show args.length = 4 from rfl]
  omega

def initial : List (Arg R) := [.const 292 0,.const 295 1]
def program := ((Segment.assignments initial).seq loop).seq transfer

theorem good : program.Good :=
  ((Segment.assignments_good _).seq loop_good).seq transfer_good

theorem init (v : Live q K T M D d p u y) :
    ∃ z, (Segment.assignments initial).RunsTo (localWidth q K+2) y z 2 ∧
      Live q K T M D d p u z ∧ z.regs 292 = 0 ∧ z.regs 295 = 1 ∧
      ∀ i : Fin R, i.val ≠ 292 → i.val ≠ 295 → z.regs i = y.regs i := by
  have ok : Arg.Safe (localWidth q K+2) y initial :=
    ⟨Nat.two_pow_pos _,Nat.one_lt_two_pow (by omega),trivial⟩
  have a (i : Fin R) (j : i.val ≠ 292) (k : i.val ≠ 295) :
      (Arg.eval y initial).regs i = y.regs i := by
    apply Arg.away
    simp [initial,Arg.dest,Fin.ext_iff,TicketPatch.R,j,k]
  have r := Segment.assign ok
  exact ⟨_,r,v.same r (Arg.mem ..) (fun i hi => a i (by omega) (by omega)),rfl,rfl,a⟩

end DFVS.Flat.WalkISA.PaintLoop
