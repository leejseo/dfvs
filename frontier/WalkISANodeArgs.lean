import WalkISANodeBase
import TicketOffset

/-! # Address, width and budget for a split -/
namespace DFVS.Flat.WalkISA.NodeLoop
open Cslib.WordRAM
open Link (Arg Segment)
open TicketPatch (R localWidth)
open Induce (Mem)
open Finset

variable {V : Type} {d : Indexed.Data V} {q K h b i a n m k w : ℕ}
  {M N T D P : Mem} {y z x : Data R} {job : Job}
  {p : Profile h b} {u : p.Ticket} {t : RamTicket.Meta p}
  {A B : Segment R}


def Mainly (y z : Data R) := ∀ j : Fin R,
  j.val < 168 ∨ (288 ≤ j.val ∧ j.val ≤ 292) → z.regs j = y.regs j

theorem Mainly.safe (k : Mainly y z) : Safe y z := fun j hj => k j (.inl hj)

theorem Mainly.trans (l : Mainly x y) (r : Mainly y z) : Mainly x z :=
  fun i h => (r i h).trans (l i h)

theorem Preserved.main (k : Preserved y z) : Mainly y z :=
  fun j h => k j (h.imp_right And.left)

def source : List (Arg R) := [.copy 260 288,.copy 261 291]
def addr : List (Arg R) := [.copy 293 277]
def save : List (Arg R) := [.copy 294 280,.const 295 1]

def address := ((Segment.assignments source).seq TicketQuery.splitPtr).seq (Segment.assignments addr)
def info := (address.seq (TicketQuery.query true)).seq (Segment.assignments save)

theorem info_good : info.Good :=
  ((((Segment.assignments_good _).seq TicketQuery.splitPtr_good).seq
    (Segment.assignments_good _)).seq (TicketQuery.query_good _)).seq (Segment.assignments_good _)

theorem address_run (g : Live q K T M D d p u y)
    (hi : i < levels p.H) (ha : a ∈ starts p.H p.r (i+1))
    (lev : y.regs 288 = i) (first : y.regs 291 = a) :
    ∃ z k, address.RunsTo (localWidth q K+2) y z k ∧ k ≤ 3+100*(h+1) ∧
      Live q K T M D d p u z ∧ Mainly y z ∧ z.regs 260 = i ∧ z.regs 261 = a ∧
      z.regs 293 = TicketQuery.splitAddr p (z.regs 67) i a := by
  have ok : Arg.Safe (localWidth q K+2) y source := ⟨trivial,trivial,trivial⟩
  obtain ⟨v,l⟩ := lift g source ok (by simp [source,Arg.dest,TicketPatch.R])
  have li : (Arg.eval y source).regs 260 = i := lev
  have fa : (Arg.eval y source).regs 261 = a := first
  obtain ⟨x,k,r,e,j⟩ := TicketQuery.offset_split v.record v.bounded li fa hi ha
  have f := Preserved.query e
  have live := v.same r e.mem f.safe
  have ready : Arg.Safe (localWidth q K+2) x addr := ⟨trivial,trivial⟩
  have kp (j : Fin R) (hj : j.val ≠ 293) : (Arg.eval x addr).regs j = x.regs j := by
    apply Arg.away
    simp [addr,Arg.dest,TicketPatch.R,Fin.ext_iff,hj]
  have fr : Mainly x (Arg.eval x addr) := fun j h => kp _ (by omega)
  have out := Segment.assign ready
  refine ⟨_,_,((Segment.assign ok).seq r).seq out,?_,live.same out (Arg.mem ..) fr.safe,
    (l.trans f).main.trans fr,(kp 260 (by decide)).trans ((e.frame 260 (by decide)).trans li),
    (kp 261 (by decide)).trans ((e.frame 261 (by decide)).trans fa),?_⟩
  · change 2+k+1 ≤ _
    have := e.time
    omega
  · rw [kp 67 (by decide),e.frame 67 (by decide)]
    exact j

theorem info_run (g : Live q K T M D d p u y)
    (hi : i < levels p.H) (ha : a ∈ starts p.H p.r (i+1))
    (lev : y.regs 288 = i) (first : y.regs 291 = a) :
    ∃ z k, info.RunsTo (localWidth q K+2) y z k ∧ k ≤ 5+200*(h+1) ∧
      Live q K T M D d p u z ∧ Mainly y z ∧
      z.regs 293 = TicketQuery.splitAddr p (z.regs 67) i a ∧
      z.regs 294 = p.sizeAt i a ∧ z.regs 279 = p.budgetAt i a ∧ z.regs 295 = 1 := by
  obtain ⟨x,k,r,t,v,c,i',a',ptr⟩ := address_run g hi ha lev first
  obtain ⟨z,ℓ,run,e,sz,bud,_⟩ := TicketQuery.interval_query v.record.toRecord v.bounded i' a' hi ha
  have f := Preserved.query e
  have live := v.same run e.mem f.safe
  have ready : Arg.Safe (localWidth q K+2) z save :=
    ⟨trivial,Nat.one_lt_two_pow (by omega),trivial⟩
  have kp (j : Fin R) (hj : j.val < 294) : (Arg.eval z save).regs j = z.regs j := by
    apply Arg.away
    simp [save,Arg.dest,TicketPatch.R,Fin.ext_iff]
    omega
  have fr : Mainly z (Arg.eval z save) := fun j h => kp _ (by omega)
  have out := Segment.assign ready
  refine ⟨_,_,(r.seq run).seq out,?_,live.same out (Arg.mem ..) fr.safe,c.trans (f.main.trans fr),
    ?_,sz,(kp 279 (by decide)).trans bud,rfl⟩
  · change k+ℓ+2 ≤ _
    have := e.time
    omega
  · rw [kp 67 (by decide),e.frame 67 (by decide),kp 293 (by decide),e.frame 293 (by decide),ptr]

end DFVS.Flat.WalkISA.NodeLoop
