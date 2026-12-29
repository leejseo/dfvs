import WalkISANodeBase

/-! # Loading the next mask rank and its target from the scheduler -/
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

def advance : List (Arg R) := [.const 260 1,.bin .add 260 260 292]
def thinArgs : List (Arg R) := [
  .copy 269 64,.copy 270 280,.bin .add 271 67 292,.load 271 271,.copy 272 64]

def next := ((Segment.assignments advance).seq (TicketQuery.query false)).seq
  (Segment.choose (.eq 292 64) (invoke thinArgs .thinRoot) (invoke thinArgs .thinNext))

theorem next_good : next.Good :=
  ((Segment.assignments_good _).seq (TicketQuery.query_good _)).seq
    (Segment.Good.choose _ (invoke_good _ _) (invoke_good _ _))

theorem query_run (g : Live q K T M D d p u y)
    (ctr : y.regs 292 = i) (hi : i+1 ≤ levels p.H) :
    ∃ x k, ((Segment.assignments advance).seq (TicketQuery.query false)).RunsTo
      (localWidth q K+2) y x k ∧ k ≤ 2+100*(h+1) ∧ Live q K T M D d p u x ∧
      Preserved y x ∧ x.regs 280 = p.count (i+1) := by
  have a := RamTicket.level_bound p
  have one := (word g (show 1 ≤ h+b by omega)).mono (show localWidth q K ≤ localWidth q K+2 by omega)
  have bound := (word g (show i+1 ≤ h+b by omega)).mono (show localWidth q K ≤ localWidth q K+2 by omega)
  have ok : Arg.Safe (localWidth q K+2) y advance := by
    simp [advance,Arg.Safe,Arg.safe,Arg.assign,Arg.value,Arg.dest,Function.update,ctr,one,Nat.add_comm 1 i,bound]
  obtain ⟨a₀,f⟩ := lift g advance ok (by simp [advance,Arg.dest,TicketPatch.R])
  have lev : (Arg.eval y advance).regs 260 = i+1 := by
    change 1+y.regs 292 = i+1
    omega
  obtain ⟨z,k,v,w,l,_⟩ := TicketQuery.anchor_query a₀.record.toRecord a₀.bounded lev hi
  have fr := Preserved.query w
  exact ⟨z,_,(Segment.assign ok).seq v,
    Nat.add_le_add_left w.time 2,a₀.same v w.mem fr.safe,f.trans fr,l⟩

set_option maxHeartbeats 650000 in
theorem digit_run (g : Live q K T M D d p u y)
    (t : RamTicket.Meta p) (ctr : y.regs 292 = i) (hi : i < t.L-1)
    (val : y.regs 280 = p.count (i+1))
    (go : Acts q h b d M N (thinning i (t.cnt (i+1)).val (ThinNest.rank t u.1 i hi)) n) :
    ∃ z k, (invoke thinArgs (if i = 0 then .thinRoot else .thinNext)).RunsTo
      (localWidth q K+2) y z k ∧ k ≤ 113+2*n ∧ Live q K T N D d p u z ∧ Preserved y z := by
  let im : i ∈ range (levels p.H-1) := mem_range.mpr (by rw [← t.levels_eq]; exact hi)
  have pos := g.record.mask im
  have ok : Arg.Safe (localWidth q K+2) y thinArgs := by
    refine ⟨trivial,trivial,?_,trivial,trivial,trivial⟩
    change Fits _ (y.regs 67+y.regs 292)
    rw [ctr]
    exact pos.addr
  have digit : y.mem (y.regs 67 + y.regs 292) = ThinNest.rank t u.1 i hi := by
    rw [ctr]; exact pos.word
  let request := thinning i (t.cnt (i+1)).val (ThinNest.rank t u.1 i hi)
  have input : DataAt request (Arg.eval y thinArgs) :=
    ⟨g.flag,val.trans (t.cnt_val _).symm,digit,g.flag⟩
  have small : Small (localWidth q K) request := by
    have z : Fits (localWidth q K) 0 := Nat.two_pow_pos _
    have hs := RamTicket.mask_size p (i+1)
    have rankFit : RamTicket.Fits h b (ThinNest.rank t u.1 i hi) :=
      (RamTicket.mask_fits p i).down (u.1 ⟨i,im⟩).isLt.le
    refine ⟨z,?_,rank g rankFit,z⟩
    change Fits _ (t.cnt (i+1)).val
    rw [t.cnt_val]
    exact word g (by omega)
  obtain ⟨z,k,r,m,f,j⟩ := invoke_run (job:=request) g thinArgs ok
    (by simp [thinArgs,Arg.dest,TicketPatch.R]) input small go
  rw [show thinArgs.length=5 from rfl] at m
  have eq : request.kind = if i = 0 then .thinRoot else .thinNext := rfl
  rw [eq] at r
  exact ⟨z,k,r,m,f,j⟩

theorem next_run (g : Live q K T M D d p u y)
    (t : RamTicket.Meta p) (ctr : y.regs 292 = i) (hi : i < t.L-1)
    (go : Acts q h b d M N (thinning i (t.cnt (i+1)).val (ThinNest.rank t u.1 i hi)) n) :
    ∃ z k, next.RunsTo (localWidth q K+2) y z k ∧ k ≤ 217*(h+1)+2*n ∧
      Live q K T N D d p u z ∧ Preserved y z := by
  obtain ⟨x,k,r,l,f,a,c⟩ := query_run g ctr (by rw [← t.levels_eq]; omega)
  have ctr' := (a 292 (.inr (by decide))).trans ctr
  obtain ⟨z,t',s,j,m,v⟩ := digit_run f t ctr' hi c go
  by_cases e : i = 0
  · rw [if_pos e] at s
    have yes : (Cond.eq 292 64).Holds x := ctr'.trans (e.trans f.flag.symm)
    exact ⟨z,_,r.seq (s.yes _ yes),by omega,m,a.trans v⟩
  rw [if_neg e] at s
  have no : ¬(Cond.eq 292 64).Holds x :=
    fun b => e (ctr'.symm.trans ((show x.regs 292 = x.regs 64 from b).trans f.flag))
  exact ⟨z,_,r.seq (s.no _ no),by omega,m,a.trans v⟩

end DFVS.Flat.WalkISA.NodeLoop
