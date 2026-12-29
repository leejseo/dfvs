import WalkISANodeThin

/-! # Iterating the nested choices at their successive offsets -/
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

def inc : List (Arg R) := [.const 264 1,.bin .add 292 292 264]

def body := next.seq (Segment.assignments inc)
def nest := Segment.repeatUntil (.eq 292 288) body

theorem nest_good : nest.Good :=
  Segment.Good.repeatUntil _ (next_good.seq (Segment.assignments_good _))

def Lap (w : ℕ) (y z : Data R) (n : ℕ) :=
  ∀ ⦃Q : Program .standard R⦄ ⦃pc : ℕ⦄, Link.At Q pc (nest.code pc) →
    Runs w Q ⟨pc,y⟩ ⟨pc,z⟩ n

theorem Lap.next (h : Lap w y x n) (go : body.RunsTo w x z m)
    (ne : x.regs 292 ≠ x.regs 288) : Lap w y z (n+(m+2)) := by
  intro Q pc at₀
  have test : Next w Q ⟨pc,x⟩ ⟨pc+1,x⟩ := by
    unfold Next
    rw [step_branch at₀.left.left.single,if_neg (show ¬(Cond.eq 292 288).Holds x from ne)]
  have arm : Link.At Q (pc+1) (body.code (pc+1)) := at₀.left.right
  have last := at₀.right
  change Link.At Q (pc+([Instr.branch (.eq 292 288) (pc+nest.size)] ++ body.code (pc+1)).length)
    [.jump pc] at last
  rw [List.length_append,List.length_singleton,body.length,← Nat.add_assoc] at last
  rw [show m+2 = 1 + m + 1 by omega]
  exact (h at₀).trans (((show Runs _ _ _ _ 1 from .single test).trans (go arm)).trans
    (.single (step_jump last.single)))

def Stable (y z : Data R) := ∀ j : Fin R,
  j.val < 168 ∨ (288 ≤ j.val ∧ j.val ≠ 292) → z.regs j = y.regs j

theorem Stable.safe (a : Stable y z) : Safe y z := fun i f => a i (.inl f)

theorem Stable.trans (l : Stable x y) (r : Stable y z) : Stable x z :=
  fun i h => (r i h).trans (l i h)

theorem increment (s : Live q K T M D d p u y) (ctr : y.regs 292 = i)
    (small : i+1 ≤ h) :
    ∃ z, (Segment.assignments inc).RunsTo (localWidth q K+2) y z 2 ∧
      Live q K T M D d p u z ∧ Stable y z ∧ z.regs 292 = i+1 := by
  have ok : Arg.Safe (localWidth q K+2) y inc := by
    refine ⟨(word s (j:=1) (by omega)).mono (by omega),?_,trivial⟩
    change Fits _ (y.regs 292+1)
    rw [ctr]
    exact (word s (j:=i+1) (by omega)).mono (by omega)
  have f : Stable y (Arg.eval y inc) := by
    intro j hj
    apply Arg.away
    simp [inc,Arg.dest,TicketPatch.R,Fin.ext_iff]
    omega
  have run := Segment.assign ok
  exact ⟨_,run,s.same run (Arg.mem _ _) f.safe,f,congrArg (·+1) ctr⟩


theorem Preserved.stable (a : Preserved y z) : Stable y z :=
  fun j h => a j (h.imp_right And.left)

theorem laps (g : Live q K T M D d p u y) (t : RamTicket.Meta p)
    (lev : y.regs 288 = i) (ctr : y.regs 292 = 0) (hi : i < t.L)
    {j : ℕ} (hj : j ≤ i) (e : Steps q h b d M N (chain t u.1 j) n) :
    ∃ z k, Lap (localWidth q K+2) y z k ∧ k ≤ 221*(j*(h+1))+2*n ∧
      Live q K T N D d p u z ∧ Stable y z ∧ z.regs 292 = j := by
  induction j generalizing N n with
  | zero =>
    obtain ⟨rfl,rfl⟩ := e.empty
    exact ⟨y,0,fun _ _ _ => .refl _,by omega,g,(Preserved.refl y).stable,ctr⟩
  | succ j ih =>
    have ok : j < t.L-1 := by omega
    rw [chain,dif_pos ok] at e
    obtain ⟨P,a,b₀,left,right,rfl⟩ := e.parts
    obtain ⟨x,k,lap,le,f,fr,jv⟩ := ih (by omega) left
    obtain ⟨z,m,r,tm,s,kp⟩ := next_run f t jv ok right.single
    have level : x.regs 288 = i := (fr 288 (.inr (by decide))).trans lev
    have l := RamTicket.level_bound p
    have l' := t.levels_eq
    obtain ⟨u,run,F,U,c⟩ := increment s ((kp 292 (.inr (by decide))).trans jv) (by omega)
    exact ⟨u,_,lap.next (r.seq run) (by omega),by rw [Nat.succ_mul j (h+1)]; omega,
      F,(fr.trans kp.stable).trans U,c⟩

theorem nest_run (g : Live q K T M D d p u y) (t : RamTicket.Meta p)
    (lev : y.regs 288 = i) (ctr : y.regs 292 = 0) (hi : i < t.L)
    (e : Steps q h b d M N (chain t u.1 i) n) :
    ∃ z k, nest.RunsTo (localWidth q K+2) y z k ∧ k ≤ 221*(i*(h+1))+2*n+1 ∧
      Live q K T N D d p u z ∧ Stable y z := by
  obtain ⟨z,k,lap,le,f,fr,jv⟩ := laps g t lev ctr hi le_rfl e
  have test : (Cond.eq 292 288).Holds z :=
    jv.trans ((fr 288 (.inr (by decide))).trans lev).symm
  refine ⟨z,k+1,?_,by omega,f,fr⟩
  intro Q pc loc
  exact (lap loc).trans ((Segment.RunsTo.stop body test) loc)

end DFVS.Flat.WalkISA.NodeLoop
