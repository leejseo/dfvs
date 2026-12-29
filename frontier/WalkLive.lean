import WalkISACall
import TicketStored
import WalkRepeat
import WalkParts

/-! # Preserving the ticket and controller while the graph changes -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Link (Arg Segment)
open TicketPatch (R localWidth joint)
open Induce (Mem)
open Indexed (Mask)
open Slots (width Words)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W X : Mask V} {q K h b c : ℕ}
  {M N T D : Mem} {y z : Data R} {G : Segment R}

variable {p : Profile h b} {u : p.Ticket} {x : Data R} {n m : ℕ}

structure Live (q K : ℕ) (T M D : Mem) (d : Indexed.Data V) {h b : ℕ}
    (p : Profile h b) (u : p.Ticket) (y : Data R) : Prop where
  frame : Frame q K h b T M D d y
  record : TicketQuery.Resident p u (localWidth q K+2) y
  flag : y.regs 64 = 0
  off : y.regs 166 = TicketPatch.base q K
  bounded : y.Bounded (localWidth q K+2)

def Safe (y z : Data R) := ∀ i : Fin R, i.val < 168 → z.regs i = y.regs i

theorem Safe.trans (l : Safe x y) (r : Safe y z) : Safe x z :=
  fun i hi => (r i hi).trans (l i hi)

theorem Away.safe (a : Away y z) : Safe y z := fun i hi => a i (.inl hi)

theorem Live.next (s : Live q K T M D d p u y)
    (r : G.RunsTo (localWidth q K+2) y z n) (f : Frame q K h b T N D d z)
    (a : Safe y z) : Live q K T N D d p u z := by
  refine ⟨f,s.record.frame ?_ (fun i e => a i (by omega)),(a _ (by decide)).trans s.flag,
    (a _ (by decide)).trans s.off,(r (Link.At.whole _)).bounded s.bounded⟩
  intro i hi
  rw [s.off] at hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [f.mem,s.frame.mem,TicketPatch.digit_word,TicketPatch.digit_word]

theorem Live.same (s : Live q K T M D d p u y)
    (r : G.RunsTo (localWidth q K+2) y z n) (eq : z.mem = y.mem)
    (a : Safe y z) : Live q K T M D d p u z := by
  have f := s.frame
  apply s.next r _ a
  exact ⟨eq.trans f.mem,(a _ (by decide)).trans f.qval,(a _ (by decide)).trans f.vs,
    (a _ (by decide)).trans f.exp,(a _ (by decide)).trans f.es,(a _ (by decide)).trans f.budget,
    (a _ (by decide)).trans f.terminals,(a _ (by decide)).trans f.ptr,
    f.limit,f.hv,f.hq,f.bq,f.bound⟩

theorem Live.dispatch {job : Job} (s : Live q K T M D d p u y)
    (args : DataAt job y) (small : Small (localWidth q K) job)
    (e : Acts q h b d M N job n) :
    ∃ z t, (WalkISA.dispatch job.kind).RunsTo (localWidth q K+2) y z t ∧ t ≤ 108+2*n ∧
      Live q K T N D d p u z ∧ Away y z := by
  obtain ⟨z,t,r,l,f,a⟩ := dispatch_run s.frame args small e
  exact ⟨z,t,r,l,s.next r f a.safe,a⟩

end DFVS.Flat.WalkISA
