import WalkISANodeNest
import WalkISANodeRead
import WalkISANodePick
import WalkPaint

/-! # The physical split worker at an internal interval -/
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


def lower : List (Arg R) := [.const 260 1,.bin .sub 288 288 260,.copy 292 64]
def prepare := read.seq (Segment.assignments lower)
def choose := (nest.seq active).seq select
def program := (prepare.seq choose).seq PaintLoop.program

theorem good : program.Good :=
  ((read_good.seq (Segment.assignments_good _)).seq
   ((nest_good.seq active_good).seq select_good)).seq PaintLoop.good

def Beyond (y z : Data R) := ∀ j : Fin R,
  j.val < 168 ∨ (289 ≤ j.val ∧ j.val ≤ 291) → z.regs j = y.regs j

theorem Beyond.safe (a : Beyond y z) : Safe y z := fun _ h => a _ (.inl h)

theorem prepare_run (live : Live q K T M D d p u y) (t : RamTicket.Meta p)
    (hi : i < t.L) (ha : a ∈ starts p.H p.r (i+1))
    (lev : y.regs 288 = i+1) (first : y.regs 291 = a)
    (e : Acts q h b d M N (reading (decide (t.L = i+1)) (i+1) a) n) :
    ∃ z k, prepare.RunsTo (localWidth q K+2) y z k ∧ k ≤ 117+2*n ∧
      Live q K T N D d p u z ∧ Beyond y z ∧ z.regs 288 = i ∧ z.regs 292 = 0 := by
  obtain ⟨x,k,r,c,v,l⟩ := read_run live t hi ha lev first e
  have ok : Arg.Safe (localWidth q K+2) x lower := by
    refine ⟨Nat.one_lt_two_pow (by omega),?_,trivial,trivial⟩
    exact (v.bounded.1 288).of_le (Nat.sub_le _ 1)
  have kp : Beyond x (Arg.eval x lower) := by
    intro j hj
    apply Arg.away
    simp [lower,Arg.dest,TicketPatch.R,Fin.ext_iff]
    omega
  have run := Segment.assign ok
  refine ⟨_,_,r.seq run,?_,v.same run (Arg.mem ..) kp.safe,?_,?_,v.flag⟩
  · change k+3 ≤ _
    omega
  · exact fun j hj => (kp j hj).trans (l j (by omega))
  · change x.regs 288 - 1 = i
    rw [l 288 (.inr (by decide)),lev,Nat.add_sub_cancel]

theorem choose_run (g : Live q K T M D d p u y) (t : RamTicket.Meta p)
    (hi : i < t.L) (ha : a ∈ starts p.H p.r (i+1))
    (lev : y.regs 288 = i) (first : y.regs 291 = a) (ctr : y.regs 292 = 0)
    (e : Steps q h b d M N (selects (row t u hi ha)) n) :
    ∃ z k, choose.RunsTo (localWidth q K+2) y z k ∧ k ≤ 500*weight h (i+1)+2*n ∧
      Live q K T N D d p u z ∧ Beyond y z ∧ z.regs 288 = i ∧
      z.regs 293 = TicketQuery.splitAddr p (z.regs 67) i a ∧ z.regs 294 = p.sizeAt i a := by
  rw [selects] at e
  obtain ⟨P,_,_,left,right,rfl⟩ := e.parts
  obtain ⟨Q,_,_,xs,last,rfl⟩ := left.parts
  obtain ⟨x,k,r,c,v,l⟩ := nest_run g t lev ctr hi xs
  have lv := (l 288 (.inr (by decide))).trans lev
  obtain ⟨z,m,s,j,f,o⟩ := active_run v lv last.single
  have li := (o 288 (.inr (by decide))).trans lv
  have fa := (o 291 (.inr (by decide))).trans ((l 291 (.inr (by decide))).trans first)
  obtain ⟨z',_,g',j',f',o',ptr,sz⟩ := select_run f t hi ha li fa right.single
  refine ⟨z',_,(r.seq s).seq g',?_,f',?_,(o' 288 (.inr (by decide))).trans li,ptr,sz⟩
  · unfold weight
    rw [Nat.succ_mul (i+1) (h+1),Nat.succ_mul i (h+1)]
    omega
  · exact fun j hj => (o' j (by omega)).trans ((o j (by omega)).trans (l j (by omega)))

theorem execute (live : Live q K T M D d p u y)
    (hi : i < (RamTicket.prepare p).val.L) (ha : a ∈ starts p.H p.r (i+1))
    (lev : y.regs 288 = i+1) (cur : y.regs 289 = stop p.H p.r (i+1) a)
    (flag : y.regs 290 = 0) (first : y.regs 291 = a)
    (e : Steps q h b d M N (WalkISA.split (RamTicket.prepare p).val u hi ha) n) :
    ∃ z t, program.RunsTo (localWidth q K+2) y z t ∧ t ≤ 3000*(weight h (i+1)+n) ∧
      Live q K T N D d p u z ∧ Safe y z ∧
      Ascend.Holds z (.direct i (stop p.H p.r (i+1) a)) := by
  let t := (RamTicket.prepare p).val
  rw [WalkISA.split] at e
  obtain ⟨P,_,_,left,right,rfl⟩ := e.parts
  obtain ⟨Q,_,_,head,mid,rfl⟩ := left.parts
  obtain ⟨x,k,r,c,v,l,lv,j⟩ := prepare_run live t hi ha lev first head.single
  obtain ⟨z,m,s,j',f,o,li,ptr,sz⟩ :=
    choose_run v t hi ha lv ((l 291 (.inr (by decide))).trans first) j mid
  have kp : Beyond y z := fun i hi => (o i hi).trans (l i hi)
  obtain ⟨z',_,g',j'',f',o',ret⟩ := PaintLoop.execute f hi ha li
    ((kp 289 (.inr (by decide))).trans cur) ((kp 290 (.inr (by decide))).trans flag)
    ((kp 291 (.inr (by decide))).trans first) ptr sz right
  have pos : 0 < weight h (i+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  exact ⟨z',_,(r.seq s).seq g',by omega,f',kp.safe.trans o',ret⟩

end DFVS.Flat.WalkISA.NodeLoop
