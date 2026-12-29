import WalkPaintLoop
import WalkISAPlan

/-! # The labels after the split rank -/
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

open TicketQuery (splitAddr)

theorem labels (v : Live q K T M D d p u y) (hi : i < (RamTicket.prepare p).val.L)
    (ha : a ∈ starts p.H p.r (i+1))
    (ptr : y.regs 293 = splitAddr p (y.regs 67) i a)
    (size : y.regs 294 = p.sizeAt i a) (one : y.regs 295 = 1) :
    Labels q K (row (RamTicket.prepare p).val u hi ha).label y := by
  let t := (RamTicket.prepare p).val
  let node := row t u hi ha
  have lev : i < levels p.H := by rw [← t.levels_eq]; exact hi
  have record := v.record.split lev ha
  have sub := (Block.holdsList_cons_iff.mp record.row).2
  have eq : node.size = p.sizeAt i a := by
    simp [WalkCalls.Node.size,node,row]
  have lim : RamTicket.wordBits h b ≤ localWidth q K := by
    have := v.frame.limit
    unfold RamTicket.wordBits localWidth
    omega
  change Labels q K node.label y
  refine ⟨?_,?_,?_,eq.symm ▸ ((RamTicket.size_bound p i ⟨a,ha⟩).trans v.frame.hq),
    Fits.mono ((RamTicket.tower_fits p (i:=i+1) lev).2) lim,size.trans eq.symm,one⟩
  · intro j
    have hj := j.isLt.trans_eq eq
    rw [ptr,sub.get _ (by simpa using hj),List.getElem_ofFn]
    rfl
  · have a := v.record.ptr
    rw [v.off] at a
    rw [ptr]
    unfold splitAddr TicketQuery.firstPlan
    omega
  · have b := record.room
    simp only [TicketQuery.splitWords,List.length_cons,List.length_ofFn] at b
    rw [ptr,eq,Nat.add_assoc,Nat.add_comm 1]
    exact b

end DFVS.Flat.WalkISA.PaintLoop
