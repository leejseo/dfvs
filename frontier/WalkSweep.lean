import WalkOpen
import WalkWorker

/-! # The complete ticket traversal -/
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

def traverse (B : Segment R) :=
  (((endpoints .init).seq loadTop).seq (loop B)).seq (endpoints .done)

theorem traverse_good (h : B.Good) : (traverse B).Good :=
  (((fixed .init).seq init_good).seq (good h)).seq (fixed .done)

theorem sweep (hb : Internal B) : Sweep (traverse B) q K 3300 := by
  intro V ft de d W h b p u x y T M N D A n frame lib flag off ptr hy proposed jobs
  obtain ⟨_,m,path,cost⟩ := proposed
  have bits : RamTicket.wordBits h b ≤ localWidth q K+2 := by
    have := frame.limit
    unfold RamTicket.wordBits localWidth; omega
  have live : Live q K T M D d p u y := ⟨frame,TicketQuery.resident lib bits ptr,flag,off,hy⟩
  obtain ⟨P,a,j,work,last,rfl⟩ := Steps.parts (A:=[beginJob]++A) (B:=[endJob]) jobs
  obtain ⟨U,i,l,start,middle,rfl⟩ := work.parts
  obtain ⟨x₁,t₁,prime,lp,w,s₁⟩ := endpoint live (k:=.init) start.single
  obtain ⟨x₂,go,v,s₂,ready⟩ := init w
  obtain ⟨x₃,t₂,r,lr,z,s₃,stop⟩ := visit hb path v ready middle
  have doneHere : done.Holds x₃ := stop.1.trans z.flag.symm
  obtain ⟨x₄,t₃,out,lo,f,s₄⟩ := endpoint z (k:=.done) last.single
  exact ⟨x₄,_,((prime.seq go).seq (r.done doneHere)).seq out,by omega,f.frame,
    ((s₁.trans s₂).trans s₃).trans s₄⟩

def full (B : Segment R) := worker (traverse B)

theorem full_good (h : B.Good) : (full B).Good := worker_good (traverse_good h)

theorem implements (hb : Internal B) (q K : ℕ) : TicketBack.Implements (full B) q K 667112 :=
  Sweep.implements (c:=3300) (G:=traverse B) (sweep hb)

end DFVS.Flat.WalkISA.OuterLoop
