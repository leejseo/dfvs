import WalkISANodeBase

/-! # Loading the current parent class and intersecting with the active mask -/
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

def blockArgs : List (Arg R) := [.copy 269 288,.copy 270 64,.copy 271 64,.copy 272 291]

def read := Segment.choose (.eq 288 110) (invoke blank .root) (invoke blockArgs .inner)

theorem read_good : read.Good :=
  Segment.Good.choose _ (invoke_good _ _) (invoke_good _ _)

set_option maxHeartbeats 700000 in
theorem read_run (g : Live q K T M D d p u y) (t : RamTicket.Meta p)
    (hi : i < t.L) (ha : a ∈ starts p.H p.r (i+1))
    (lev : y.regs 288 = i+1) (first : y.regs 291 = a)
    (go : Acts q h b d M N (reading (decide (t.L = i+1)) (i+1) a) n) :
    ∃ z k, read.RunsTo (localWidth q K+2) y z k ∧
      k ≤ 114+2*n ∧ Live q K T N D d p u z ∧ Preserved y z := by
  have eq : y.regs 110 = t.L := g.record.levels_eq.trans t.levels_eq.symm
  by_cases root : t.L = i+1
  · rw [reading,if_pos (decide_eq_true root)] at go
    obtain ⟨z,c,r,l,f,a⟩ := blank_run g .root go
    have yes : (Cond.eq 288 110).Holds y := lev.trans (eq.trans root).symm
    exact ⟨z,_,r.yes _ yes,by omega,f,a⟩
  rw [reading,if_neg (fun e => root (of_decide_eq_true e))] at go
  have li : i < levels p.H := t.levels_eq ▸ hi
  have area := RamTicket.level_bound p
  have first' := (mem_starts.mp ha).2.1.trans p.ht
  let j : Job := {kind:=.inner,depth:=i+1,arg:=a}
  have bnd : Fits (localWidth q K) 0 := Nat.two_pow_pos _
  have data : DataAt j (Arg.eval y blockArgs) := ⟨lev,g.flag,g.flag,first⟩
  have e : Small (localWidth q K) j :=
    ⟨word g (j:=i+1) (by omega),bnd,bnd,word g (j:=a) (by omega)⟩
  obtain ⟨z,c,r,l,f,v⟩ := invoke_run g blockArgs (by simp [Arg.Safe,Arg.safe,blockArgs])
    (by simp [blockArgs,Arg.dest,TicketPatch.R]) data e go
  have no : ¬(Cond.eq 288 110).Holds y :=
    fun c => root (eq.symm.trans ((show y.regs 288 = y.regs 110 from c).symm.trans lev))
  rw [show blockArgs.length = 4 from rfl] at l
  exact ⟨z,_,r.no _ no,by omega,f,v⟩

def active := Segment.choose (.eq 288 64) (invoke blank .plain) (invoke blank .nested)

theorem active_good : active.Good :=
  Segment.Good.choose _ (invoke_good _ _) (invoke_good _ _)

theorem active_run (g : Live q K T M D d p u y) (lev : y.regs 288 = i)
    (go : Acts q h b d M N (intersection i) n) :
    ∃ z k, active.RunsTo (localWidth q K+2) y z k ∧
      k ≤ 114+2*n ∧ Live q K T N D d p u z ∧ Preserved y z := by
  by_cases e : i = 0
  · rw [intersection,if_pos e] at go
    obtain ⟨z,c,r,l,f,a⟩ := blank_run g .plain go
    have yes : (Cond.eq 288 64).Holds y := lev.trans (e.trans g.flag.symm)
    exact ⟨z,_,r.yes _ yes,by omega,f,a⟩
  rw [intersection,if_neg e] at go
  obtain ⟨z,c,r,l,f,a⟩ := blank_run g .nested go
  have no : ¬(Cond.eq 288 64).Holds y :=
    fun c => e (lev.symm.trans ((show y.regs 288 = y.regs 64 from c).trans g.flag))
  exact ⟨z,_,r.no _ no,by omega,f,a⟩

end DFVS.Flat.WalkISA.NodeLoop
