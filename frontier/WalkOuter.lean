import WalkISALeaf
import WalkPaint

/-! # One complete visit in the interval preorder -/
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

def Internal (B : Segment R) : Prop :=
  ∀ {V : Type} {d : Indexed.Data V} {q K h b i a n : ℕ} {p : Profile h b} {u : p.Ticket}
      {M N T D : Mem} {y : Data R},
      Live q K T M D d p u y → ∀ (hi : i < (RamTicket.prepare p).val.L)
        (ha : a ∈ starts p.H p.r (i+1)),
      y.regs 288 = i+1 → y.regs 289 = stop p.H p.r (i+1) a →
      y.regs 290 = 0 → y.regs 291 = a →
      Steps q h b d M N (split (RamTicket.prepare p).val u hi ha) n →
      ∃ z t, B.RunsTo (localWidth q K+2) y z t ∧ t ≤ 3000*(weight h (i+1)+n) ∧
        Live q K T N D d p u z ∧ Safe y z ∧ Ascend.Holds z (.direct i (stop p.H p.r (i+1) a))

def test : Cond R := .eq 288 64
def done : Cond R := .eq 289 64
def body (B : Segment R) :=
  Ascend.program.seq (Segment.choose test LeafLoop.program B)

def loop (B : Segment R) := Segment.repeatUntil done (body B)

theorem good (hb : B.Good) : (loop B).Good :=
  Segment.Good.repeatUntil _ (Ascend.good.seq (Segment.Good.choose _ LeafLoop.good hb))
theorem start (entry : Entry p i (stop p.H p.r i a) cu)
    (v : Live q K T M D d p u y) (atCur : Ascend.Holds y cu)
    (hi : i ≤ levels p.H) (ha : a ∈ starts p.H p.r i) :
    ¬done.Holds y ∧
    ∃ z t, Ascend.program.RunsTo (localWidth q K+2) y z t ∧ t ≤ 220*weight h i ∧
      Live q K T M D d p u z ∧ Safe y z ∧ z.regs 288 = i ∧
      z.regs 289 = stop p.H p.r i a ∧ z.regs 290 = 0 ∧ z.regs 291 = a := by
  obtain ⟨z,t,r,b,e,k,l,c,f,g⟩ :=
    Ascend.execute v.record.toRecord v.bounded v.flag hi ha entry atCur
  have s : Safe y z := fun i hi => k i (.inl (by omega))
  refine ⟨?_,z,t,r,b,v.same r e s,s,l,c,f,g⟩
  have low : 1 ≤ stop p.H p.r i a := (mem_starts.mp ha).1.trans (stop_bounds ha).1
  change y.regs 289 ≠ y.regs 64
  rw [v.flag]
  cases entry with
  | direct => rw [atCur.2.1]; omega
  | seek => rw [atCur.1]; omega

def Rounds (B : Segment R) (q K : ℕ) (T N D : Mem) (d : Indexed.Data V)
    {h b : ℕ} (p : Profile h b) (u : p.Ticket) (y : Data R) (cv : Cursor) (m n : ℕ) :=
  ∃ z t, (body B).Rounds done (localWidth q K+2) y z t ∧ t ≤ 3300*(m+n) ∧
    Live q K T N D d p u z ∧ Safe y z ∧ Ascend.Holds z cv
theorem visit (hb : Internal B) (path : Motion (RamTicket.prepare p).val u cu cv A m)
    (v : Live q K T M D d p u y) (atCur : Ascend.Holds y cu) (e : Steps q h b d M N A n) :
    Rounds B q K T N D d p u y cv m n := by
  induction path generalizing M N n y with
  | stay =>
    obtain ⟨rfl,rfl⟩ := e.empty
    exact ⟨y,0,.nil _,le_rfl,v,fun _ _ => rfl,atCur⟩
  | @leaf a cu ha go =>
    have ha' : a ∈ starts p.H p.r 0 := by rw [starts_zero]; exact mem_Icc.mpr ha
    have entry : Entry p 0 (stop p.H p.r 0 a) cu := by rwa [stop_zero ha']
    obtain ⟨no,x,t,r,l,f,k,i',c',z',a'⟩ := start entry v atCur (Nat.zero_le _) ha'
    rw [stop_zero ha'] at c'
    obtain ⟨z,j,g,b,w,h',out⟩ := LeafLoop.execute f ha i' c' z' a' e
    have yes : test.Holds x := i'.trans f.flag.symm
    have pos : 0 < weight h 0 := by simp [weight]
    exact ⟨z,_,.step no (r.seq (g.yes B yes)),by omega,w,k.trans h',out⟩
  | @node i a cu hi ha go =>
    have hi' : i+1 ≤ levels p.H := by rwa [← (RamTicket.prepare p).val.levels_eq]
    obtain ⟨no,x,t,r,l,f,k,i',c',z',a'⟩ := start go v atCur hi' ha
    obtain ⟨z,j,g,b,w,h',out⟩ := hb f hi ha i' c' z' a' e
    have neg : ¬test.Holds x := by change x.regs 288 ≠ x.regs 64; rw [i',f.flag]; omega
    have pos : 0 < weight h (i+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    exact ⟨z,_,.step no (r.seq (g.no LeafLoop.program neg)),by omega,w,k.trans h',out⟩
  | seq _ _ l r =>
    obtain ⟨P,n₁,n₂,f,g,rfl⟩ := e.parts
    obtain ⟨x,s,o,b,w,k,c⟩ := l v atCur f
    obtain ⟨z,t,r,a,h',k',endAt⟩ := r w c g
    exact ⟨z,_,o.trans r,by omega,h',k.trans k',endAt⟩

end DFVS.Flat.WalkISA.OuterLoop
