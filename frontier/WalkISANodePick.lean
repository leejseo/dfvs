import WalkISANodeArgs

/-! # The first interval is taken outright. All others use the gate selector. -/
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


def choiceArgs : List (Arg R) := [.copy 269 279,.copy 270 294,.load 271 293,.copy 272 64]

def gate := Segment.choose (.eq 291 295) (invoke blank .take) (invoke choiceArgs .choose)

def select := info.seq gate

theorem select_good : select.Good :=
  info_good.seq (Segment.Good.choose _ (invoke_good _ _) (invoke_good _ _))

theorem split_digit (g : Live q K T M D d p u y) (t : RamTicket.Meta p)
    (hi : i < t.L) (ha : a ∈ starts p.H p.r (i+1))
    (ptr : y.regs 293 = TicketQuery.splitAddr p (y.regs 67) i a) :
    y.mem (y.regs 293) = (row t u hi ha).split.1.val := by
  rw [ptr]
  have r := g.record.split (t.levels_eq ▸ hi) ha
  exact (Block.holdsList_cons_iff.mp r.row).1

theorem gate_run (g : Live q K T M D d p u y) (z : WalkCalls.Node h b i)
    (first : y.regs 291 = z.a) (one : y.regs 295 = 1)
    (size : y.regs 294 = z.size) (bound : y.regs 279 = z.bound)
    (digit : y.mem (y.regs 293) = z.split.1.val)
    (go : Acts q h b d M N (pick z) n) :
    ∃ x k, gate.RunsTo (localWidth q K+2) y x k ∧ k ≤ 114+2*n ∧
      Live q K T N D d p u x ∧ Preserved y x := by
  by_cases e : z.a = 1
  · rw [pick,if_pos e] at go
    obtain ⟨x,k,r,t,v,c⟩ := blank_run g .take go
    have yes : (Cond.eq 291 295).Holds y := first.trans (e.trans one.symm)
    exact ⟨x,_,r.yes _ yes,by omega,v,c⟩
  rw [pick,if_neg e] at go
  have no : ¬(Cond.eq 291 295).Holds y :=
    fun c => e (first.symm.trans ((show y.regs 291 = y.regs 295 from c).trans one))
  let j : Job := {kind:=.choose,depth:=z.bound,size:=z.size,rank:=z.split.1.val}
  have ready : DataAt j (Arg.eval y choiceArgs) := ⟨bound,size,digit,g.flag⟩
  have cap : z.bound ≤ b := by
    rw [WalkCalls.Node.bound,z.t.budget_val]
    exact RamTicket.budget_bound z.p i ⟨z.a,z.ha⟩
  have sm : Small (localWidth q K) j :=
    ⟨word g (cap.trans (Nat.le_add_left _ _)),
      word g (z.fields.2.2.2.trans (Nat.le_add_right _ _)),
      rank g ((option z).down (Nat.le_succ _)),Nat.two_pow_pos _⟩
  have ok : Arg.Safe (localWidth q K+2) y choiceArgs := ⟨trivial,trivial,trivial,trivial,trivial⟩
  obtain ⟨x,k,r,t,v,c⟩ := invoke_run (job:=j) g choiceArgs ok
    (by simp [choiceArgs,Arg.dest,TicketPatch.R]) ready sm go
  rw [show choiceArgs.length = 4 from rfl] at t
  exact ⟨x,_,r.no _ no,by omega,v,c⟩

theorem select_run (g : Live q K T M D d p u y) (t : RamTicket.Meta p)
    (hi : i < t.L) (ha : a ∈ starts p.H p.r (i+1))
    (lev : y.regs 288 = i) (first : y.regs 291 = a)
    (go : Acts q h b d M N (pick (row t u hi ha)) n) :
    ∃ z k, select.RunsTo (localWidth q K+2) y z k ∧ k ≤ 319*(h+1)+2*n ∧
      Live q K T N D d p u z ∧ Mainly y z ∧
      z.regs 293 = TicketQuery.splitAddr p (z.regs 67) i a ∧ z.regs 294 = p.sizeAt i a := by
  obtain ⟨x,k,r,l,v,fr,ptr,sz,bud,one⟩ := info_run g (t.levels_eq ▸ hi) ha lev first
  have s : x.regs 294 = (row t u hi ha).size := by
    simp only [WalkCalls.Node.size,RamTicket.val_attach,row,t.width_val,sz]
  have b₀ : x.regs 279 = (row t u hi ha).bound := bud.trans (t.budget_val i a).symm
  have a₀ := (fr 291 (.inr (by decide))).trans first
  obtain ⟨z,m,f,j,F,pair⟩ := gate_run v (row t u hi ha) a₀ one s b₀ (split_digit v t hi ha ptr) go
  exact ⟨z,_,r.seq f,by omega,F,fr.trans pair.main,
    by rw [pair 293 (.inr (by decide)),pair 67 (.inl (by decide)),ptr],
    (pair 294 (.inr (by decide))).trans sz⟩

end DFVS.Flat.WalkISA.NodeLoop
