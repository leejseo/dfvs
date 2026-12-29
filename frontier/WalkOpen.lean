import WalkOuter
import WalkVote

/-! # Entering and leaving the traversal -/
namespace DFVS.Flat.WalkISA.OuterLoop
open Cslib.WordRAM
open Link (Arg Segment)
open TicketPatch (R localWidth joint)
open Induce (Mem)
open Indexed (Mask)
open Slots (width Words)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W X : Mask V} {q K h b c : ℕ}
  {M N T D : Mem} {y z : Data R} {G : Segment R}

variable {p : Profile h b} {u : p.Ticket} {x : Data R} {n m : ℕ}

open Finset
variable {i a : ℕ} {cu cv : Cursor} {A : List Job} {B : Segment R}

def initCursor (p : Profile h b) :=
  if p.H = 0 then Cursor.seek 0 else .direct (levels p.H) p.H

def assign : List (Arg R) := [.copy 288 110,.copy 289 96,.const 290 0]
def mark : Segment R := Segment.choose (.eq 289 64) (Segment.assignments [.const 290 1]) (Segment.assignments [])
def loadTop := (Segment.assignments assign).seq mark

theorem init_good : loadTop.Good :=
  (Segment.assignments_good _).seq
    (Segment.Good.choose _ (Segment.assignments_good _) (Segment.assignments_good _))

theorem init (v : Live q K T M D d p u y) :
    ∃ z, loadTop.RunsTo (localWidth q K+2) y z 5 ∧ Live q K T M D d p u z ∧
      Safe y z ∧ Ascend.Holds z (initCursor p) := by
  have ok : Arg.Safe (localWidth q K+2) y assign := ⟨trivial,trivial,Nat.two_pow_pos _,trivial⟩
  let x := Arg.eval y assign
  have k : Safe y x := by
    intro i hi
    apply Arg.away
    simp [assign,Arg.dest,Fin.ext_iff,TicketPatch.R]
    omega
  have r := Segment.assign ok
  have w := v.same r (Arg.mem ..) k
  have lev : x.regs 288 = levels p.H := v.record.levels_eq
  have endpt : x.regs 289 = p.H := v.record.height
  have flag : x.regs 290 = 0 := rfl
  have t : (Cond.eq 289 64).Holds x ↔ p.H = 0 := by
    change x.regs 289 = x.regs 64 ↔ _
    rw [endpt,w.flag]
  by_cases h : p.H = 0
  · have a : Arg.Safe (localWidth q K+2) x [.const 290 1] :=
      ⟨Nat.one_lt_two_pow (by omega),trivial⟩
    have b : Safe x (Arg.eval x [.const 290 1]) := by
      intro i hi
      apply Arg.away
      simp [Arg.dest,Fin.ext_iff,TicketPatch.R]
      omega
    refine ⟨_,r.seq ((Segment.assign a).yes _ (t.mpr h)),w.same (Segment.assign a)
      (Arg.mem ..) b,k.trans b,?_⟩
    rw [initCursor,if_pos h]
    exact ⟨endpt.trans h,rfl⟩
  have a : Arg.Safe (localWidth q K+2) x [] := trivial
  refine ⟨x,r.seq ((Segment.assign a).no _ (mt t.mp h)),w,k,?_⟩
  rw [initCursor,if_neg h]
  exact ⟨lev,endpt,flag⟩

def endpoints (k : Kind) := (Segment.assignments blankArgs).seq (dispatch k)

theorem fixed (k : Kind) : (endpoints k).Good :=
  (Segment.assignments_good _).seq (dispatch_good _)

theorem endpoint (v : Live q K T M D d p u y) {k : Kind}
    (a : Acts q h b d M N {kind:=k} n) :
    ∃ z t, (endpoints k).RunsTo (localWidth q K+2) y z t ∧ t ≤ 112+2*n ∧
      Live q K T N D d p u z ∧ Safe y z := by
  obtain ⟨x,r,f,kp,e⟩ := clean_args v.frame
  have w := v.next r f kp.safe
  have small : Small (localWidth q K) {kind:=k} :=
    ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,Nat.two_pow_pos _,Nat.two_pow_pos _⟩
  obtain ⟨z,t,g,l,j,h⟩ := w.dispatch (job:={kind:=k}) ⟨e.depth,e.size,e.rank,e.arg⟩ small a
  exact ⟨z,_,r.seq g,by omega,j,kp.safe.trans h.safe⟩

end DFVS.Flat.WalkISA.OuterLoop
