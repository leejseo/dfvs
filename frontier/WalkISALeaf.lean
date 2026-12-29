import WalkISAReadLoop
import TicketAddress

/-! # Executing a leaf using its inline deletion count and cut digit -/
namespace DFVS.Flat.WalkISA.LeafLoop
open Cslib.WordRAM Finset
open Link (Arg Segment)
open TicketPatch (R localWidth)
open Induce (Mem)
variable {V : Type} {d : Indexed.Data V} {q K h b i a n k : ℕ}
  {p : Profile h b} {u : p.Ticket} {T M N D : Mem} {y z x : Data R}

open TicketQuery (cutPtr cutPtr_good offset_cut)

def select := (Segment.assignments [.copy 261 289]).seq cutPtr

def args : List (Arg R) := [
  .const 269 0,.const 270 0,.load 271 277,
  .const 290 1,.bin .sub 289 289 290,
  .bin .add 272 166 81,.bin .add 272 272 289,.load 272 272]

def remove := (Segment.assignments args).seq (dispatch .remove)

def program := ReadLoop.program.seq (select.seq remove)

theorem good : program.Good :=
  ReadLoop.good.seq (((Segment.assignments_good _).seq cutPtr_good).seq
    ((Segment.assignments_good _).seq (dispatch_good _)))

theorem pointer (live : Live q K T M D d p u y) (ha : 1 ≤ a ∧ a ≤ p.H)
    (cur : y.regs 289 = a) :
    ∃ z t, select.RunsTo (localWidth q K+2) y z t ∧ t ≤ 1+100*(h+1) ∧
      Live q K T M D d p u z ∧ Safe y z ∧ z.regs 289 = a ∧
      z.mem (z.regs 277) = (u.2.1 ⟨a,mem_Icc.mpr ha⟩).val := by
  have ok : Arg.Safe (localWidth q K+2) y [.copy 261 289] := ⟨trivial,trivial⟩
  have keep : Safe y (Arg.eval y [.copy 261 289]) := by
    intro i hi
    exact Function.update_of_ne (show i ≠ 261 by intro e; rw [e] at hi; contradiction) _ _
  have r := Segment.assign ok
  have s := live.same r (Arg.mem ..) keep
  obtain ⟨z,t,g,k,_,m⟩ := offset_cut s.record s.bounded (j:=a) cur (mem_Icc.mpr ha)
  have away : Safe _ z := fun i h => k.frame i (.inl (by omega))
  exact ⟨_,_,r.seq g,Nat.add_le_add_left k.time _,s.same g k.mem away,keep.trans away,
    (k.frame _ (by decide)).trans cur,m⟩

theorem setup (live : Live q K T M D d p u y) (ha : 1 ≤ a ∧ a ≤ p.H)
    (cur : y.regs 289 = a) (rank : y.mem (y.regs 277) = (u.2.1 ⟨a,mem_Icc.mpr ha⟩).val) :
    let r := cut (p.z a) (u.2.1 ⟨a,mem_Icc.mpr ha⟩).val
    Arg.Safe (localWidth q K+2) y args ∧ DataAt r (Arg.eval y args) ∧
      Small (localWidth q K) r ∧ Safe y (Arg.eval y args) ∧
      Ascend.Holds (Arg.eval y args) (.seek (a-1)) := by
  intro r
  have one := (ReadLoop.small live (v:=a) ((ha.2.trans p.ht).trans live.frame.hq)).mono
    (Nat.le_add_right _ 2)
  have ok : Arg.Safe (localWidth q K+2) y args := by
    have room := live.record.row_end
    have := p.ht
    simp [args,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,cur]
    exact ⟨one.of_le ha.1,one.of_le (Nat.sub_le _ _),room.of_le (by omega),room.of_le (by omega)⟩
  refine ⟨ok,⟨rfl,rfl,rank,?_⟩,⟨fits_zero _,fits_zero _,?_,?_⟩,?_,?_,rfl⟩
  · change y.mem (y.regs 166 + y.regs 81 + (y.regs 289-1)) = p.z a
    rw [cur]
    exact live.record.rows.size a ha.1 ha.2
  · have up : Fits (RamTicket.wordBits h b) r.rank :=
      (RamTicket.cut_fits p ⟨a,mem_Icc.mpr ha⟩).down (u.2.1 ⟨a,mem_Icc.mpr ha⟩).isLt.le
    have := live.frame.limit
    exact up.mono (by unfold RamTicket.wordBits localWidth; omega)
  · exact ReadLoop.small live ((RamTicket.width_bound p ⟨a,mem_Icc.mpr ha⟩).trans live.frame.bq)
  · intro i hi
    apply Arg.away
    simp [args,Arg.dest,R,Fin.ext_iff]; omega
  exact congrArg (·-1) cur

theorem execute (live : Live q K T M D d p u y) (ha : 1 ≤ a ∧ a ≤ p.H)
    (lev : y.regs 288 = 0) (cur : y.regs 289 = a) (_flag : y.regs 290 = 0)
    (first : y.regs 291 = a) (e : Steps q h b d M N (bottom (RamTicket.prepare p).val u ha) n) :
    ∃ z t, program.RunsTo (localWidth q K+2) y z t ∧ t ≤ 3000*(weight h 0+n) ∧
      Live q K T N D d p u z ∧ (∀ j: Fin R,j.val < 168 → z.regs j = y.regs j) ∧
      Ascend.Holds z (.seek (a-1)) := by
  let r := reading (decide ((RamTicket.prepare p).val.L = 0)) 0 a
  let v := cut (p.z a) (u.2.1 ⟨a,mem_Icc.mpr ha⟩).val
  obtain ⟨P,n₁,n₂,l,c,le⟩ := Steps.parts (A:=[r]) (B:=[v]) e
  obtain ⟨x,t,f,lf,s,g⟩ := ReadLoop.execute live (Nat.zero_le _) ha.2 lev first l.single
  obtain ⟨m,i,h₁,lh,b,aw,ax,rank⟩ := pointer s ha ((g 289 (.inr (by decide))).trans cur)
  obtain ⟨ok,inReg,small,keep,out⟩ := setup b ha ax rank
  have boot := Segment.assign ok
  have ready := b.same boot (Arg.mem ..) keep
  obtain ⟨z,k,h₂,lk,done,endKeep⟩ := ready.dispatch inReg small c.single
  refine ⟨z,_,f.seq (h₁.seq (boot.seq h₂)),?_,done,((g.safe.trans aw).trans keep).trans endKeep.safe,
    (endKeep 289 (.inr (by decide))).trans out.1,
    (endKeep 290 (.inr (by decide))).trans out.2⟩
  change t+(i+(8+k)) ≤ _
  unfold weight
  omega

end DFVS.Flat.WalkISA.LeafLoop
