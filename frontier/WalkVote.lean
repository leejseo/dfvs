import WalkWork

/-! # Returning the verified proposal bit to the scheduler -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Link (Arg Segment)
open TicketPatch (R localWidth joint)
open Induce (Mem)
open Indexed (Mask)
open Slots (width Words)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W X : Mask V} {q K h b c : ℕ}
  {M N T D : Mem} {y z : Data R} {G : Segment R}

def blankArgs := blanks [269,270,271,272]
def vote := (Segment.assignments blankArgs).seq (call WalkCheck.block 64)

theorem vote_good : vote.Good :=
  (Segment.assignments_good _).seq (call_good WalkCheck.good _)

theorem clean_args (s : Frame q K h b T M D d y) :
    ∃ x, (Segment.assignments blankArgs).RunsTo (localWidth q K+2) y x 4 ∧
      Frame q K h b T M D d x ∧ Away y x ∧ DataAt endJob x := by
  have a : Arg.Safe (localWidth q K+2) y blankArgs := zero_ok
  let x := Arg.eval y blankArgs
  have f : Away y x := by
    intro i e
    unfold x blankArgs
    rw [zero_get,if_neg]
    unfold kept at e
    simp [Fin.ext_iff,TicketPatch.R]
    omega
  exact ⟨x,Segment.assign a,s.next f ((Arg.mem ..).trans s.mem) s.bound,f,⟨rfl,rfl,rfl,rfl⟩⟩

variable [Fintype V] [DecidableEq V]
theorem vote_run (s : Frame q K h b T M D d y) (hd : d.Valid)
    (checked : CheckSet.Tested q 0 (14*q) b M N key d X W) :
    ∃ z n, vote.RunsTo (localWidth q K+2) y z n ∧ n ≤ 112+2*(200*CheckSet.charge d X) ∧
      TicketPatch.Post q K T N D (d.checkSet W b X).val y z := by
  obtain ⟨x,r,f,e,a⟩ := clean_args s
  have small : Small (localWidth q K) endJob :=
    ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,Nat.two_pow_pos _,Nat.two_pow_pos _⟩
  obtain ⟨z,n,g,l,mem,_,keep,out⟩ := call_run f a small WalkCheck.good 64
      (N:=N) (n:=200*CheckSet.charge d X)
      (P:=fun i => i = (d.checkSet W b X).val.isSome.toNat) (by
    intro v hv m args
    rw [← m] at checked
    obtain ⟨z,n,g,k,o,l⟩ := WalkCheck.execute args.toHeader hd f.hv args.budget
      (fits q K) hv checked
    exact ⟨z,n,g,k,l,o⟩)
  refine ⟨z,_,r.seq g,by omega,mem,out,?_⟩
  intro i hi ne
  exact (keep i (.inl hi) ne).trans (e i (.inl hi))

end DFVS.Flat.WalkISA
