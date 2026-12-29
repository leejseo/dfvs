import WalkLive
import WalkAscend

/-! # Reading the active block at a computed interval -/
namespace DFVS.Flat.WalkISA.ReadLoop
open Cslib.WordRAM Finset
open Link (Arg Segment)
open TicketPatch (R localWidth)
open Induce (Mem)
variable {V : Type} {d : Indexed.Data V} {q K h b i a n k : ℕ}
  {p : Profile h b} {u : p.Ticket} {T M N D : Mem} {y z x : Data R}

def args (top : Bool) : List (Arg R) :=
  [if top then .const 269 0 else .copy 269 288,.const 270 0,.const 271 0,
    if top then .const 272 0 else .copy 272 291]

def arm (top : Bool) := (Segment.assignments (args top)).seq
  (dispatch (if top then .root else .inner))

def program := Segment.choose (.eq 110 288) (arm true) (arm false)

theorem arm_good (t : Bool) : (arm t).Good :=
  (Segment.assignments_good _).seq (dispatch_good _)

theorem good : program.Good := Segment.Good.choose _ (arm_good _) (arm_good _)

theorem small (live : Live q K T M D d p u y) {v : ℕ} (hv : v ≤ q) :
    Fits (localWidth q K) v := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) live.frame.hv
  exact ((Pivot.room hq).mono (fits q K)).of_le (by omega)

theorem exec (top : Bool) (live : Live q K T M D d p u y) (hi : i ≤ levels p.H) (ha : a ≤ p.H)
    (lev : y.regs 288 = i) (first : y.regs 291 = a)
    (e : Acts q h b d M N (reading top i a) n) :
    ∃ z t, (arm top).RunsTo (localWidth q K+2) y z t ∧ t ≤ 112+2*n ∧
      Live q K T N D d p u z ∧ Away y z := by
  have ok : Arg.Safe (localWidth q K+2) y (args top) := by
    cases top <;> simp [args,Arg.Safe,Arg.safe,Arg.value]
  have off : Away y (Arg.eval y (args top)) := by
    intro j hj
    apply Arg.away
    unfold kept at hj
    cases top <;> simp [args,Arg.dest,TicketPatch.R,Fin.ext_iff] <;> omega
  have start := Segment.assign ok
  have s := live.same start (Arg.mem ..) off.safe
  have ctrl : DataAt (reading top i a) (Arg.eval y (args top)) := by
    cases top
    · exact ⟨lev,rfl,rfl,first⟩
    exact ⟨rfl,rfl,rfl,rfl⟩
  have fits : Small (localWidth q K) (reading top i a) := by
    cases top
    · exact ⟨small live (hi.trans ((RamTicket.level_bound p).trans live.frame.hq)),fits_zero _,
        fits_zero _,small live (ha.trans (p.ht.trans live.frame.hq))⟩
    exact ⟨fits_zero _,fits_zero _,fits_zero _,fits_zero _⟩
  obtain ⟨z,n',r,l,out,g⟩ := s.dispatch ctrl fits e
  rw [show (reading top i a).kind = (if top then .root else .inner) by cases top <;> rfl] at r
  refine ⟨_,_,start.seq r,?_,out,off.trans g⟩
  change 4+n' ≤ _
  omega

theorem execute (live : Live q K T M D d p u y) (hi : i ≤ levels p.H) (ha : a ≤ p.H)
    (lev : y.regs 288 = i) (first : y.regs 291 = a)
    (e : Acts q h b d M N (reading (decide ((RamTicket.prepare p).val.L = i)) i a) n) :
    ∃ z t, program.RunsTo (localWidth q K+2) y z t ∧ t ≤ 114+2*n ∧
      Live q K T N D d p u z ∧ Away y z := by
  rw [(RamTicket.prepare p).val.levels_eq] at e
  by_cases test : levels p.H = i
  · rw [decide_eq_true test] at e
    obtain ⟨z,t,r,l,out,f⟩ := exec true live hi ha lev first e
    have yes : (Cond.eq 110 288).Holds y :=
      live.record.levels_eq.trans (test.trans lev.symm)
    exact ⟨_,_,r.yes (arm false) yes,by omega,out,f⟩
  rw [decide_eq_false test] at e
  obtain ⟨z,t,r,l,out,f⟩ := exec false live hi ha lev first e
  have no : ¬ (Cond.eq 110 288).Holds y := by
    change y.regs 110 ≠ y.regs 288
    rw [live.record.levels_eq,lev]
    exact test
  exact ⟨_,_,r.no (arm true) no,by omega,out,f⟩

end DFVS.Flat.WalkISA.ReadLoop
