import BackDelivery

/-! # One visit to an archived vertex -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Segment At)
open Relocate (Code)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
open Restoration (other flag)
open Ascent (slot)
variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
    {q k h len i j pc t : ℕ} {key : V → ℕ} {v : V} {x : Data R}
    {M N A : Mem} {X : Mask V} {Q : Code R}

def prefixScan := (Segment.assignments readArgs).seq insert
def thenCompress := compression.seq deliver
def continuation := Segment.choose (.eq 47 61) empty thenCompress
def stepFrame := prefixScan.seq continuation

theorem frame_good : stepFrame.Good :=
  ((Segment.assignments_good _).seq insert_good).seq
    (.choose _ (Segment.assignments_good _) (good.seq deliver_good))

def workerSite (pc : ℕ) := pc+prefixScan.size+1+offset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
theorem resumeAt {K : ℕ} (p : At Q pc (continuation.code pc))
    (c : Cursor x q k d.vs.length len j i h) (mem : x.mem = pair (width q) M A)
    (ha : Words (width q) A) (hw : Words (width q) M) (l : Restoration.Location q M key i d v)
    (hh : h = 0 ∨ h = q ∨ h = 2*q)
    (u : LinkTrial.Input (low (m:=16) x) d q (slot q i+1) (other q h) j)
    (bit : x.regs 47 = flag d X v j)
    {B : Mem} (r : Accumulator.Resume q key d (Reinsert.enlarged d X v)
      (other q h) j (flag d X v j) M B)
    (globalK : x.regs 51 = K) (lim : (d.card (Reinsert.enlarged d X v)).val+j ≤ K)
    (a : Restoration.Delivery q (other q h) B N key d X v j) :
    ∃ z C n, Trace key q Q (pc+1+offset) K ⟨pc,x⟩ ⟨pc+continuation.size,z⟩ n ∧
      z.mem = pair (width q) N C ∧ Words (width q) C ∧ Keep x z ∧
      z.regs 47 = Accumulator.flag (Restoration.insert d X v j).1 ∧
      n ≤ Accumulator.charge d (Reinsert.enlarged d X v) j (flag d X v j) +
        2*Restoration.deliverTime d+20 := by
  by_cases hit : flag d X v j = 1
  · rw [Accumulator.Resume,if_pos hit] at r
    rw [Restoration.Delivery,if_pos hit] at a
    subst B N
    have one := bit.trans hit
    have e : (Cond.eq 47 61).Holds x := one.trans c.one.symm
    refine ⟨x,A,1,.code (((idle _ _).yes _ e) p),mem,ha,fun _ _ => rfl,?_,by omega⟩
    simp [Restoration.insert,Restoration.continuation,Reinsert.resume,hit,one,Accumulator.flag]
  have no : ¬(Cond.eq 47 61).Holds x := by
    change x.regs 47 ≠ x.regs 61
    rw [bit,c.one]
    exact hit
  have fall : Next (width q+1) Q ⟨pc,x⟩ ⟨pc+1,x⟩ := by
    unfold Next
    rw [step_branch p.left.left.left.single,if_neg no]
  have call : At Q (pc+1) (thenCompress.code (pc+1)) := p.left.left.right
  obtain ⟨start,back⟩ := Segment.split call
  obtain ⟨y,C,n,e,m,w,f,o,le⟩ := compress start u mem l.vol ha globalK lim (l.source hw) hit r
  obtain ⟨z,k,g,h,b,s,t⟩ := delivery (c.frame f) m l.vol (resume_words r hit) hh hit o a
  have last := p.left.right.single
  simp only [List.length_append,List.length_cons,List.length_nil,Segment.length,← Nat.add_assoc] at last
  have jump : Next (width q+1) Q ⟨pc+1+compression.size+deliver.size,z⟩
      ⟨pc+continuation.size,z⟩ := by
    change Next _ _ _ ⟨pc+(1+(compression.size+deliver.size)+1+empty.size),z⟩
    rw [← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
    exact step_jump last
  exact ⟨_,C,1+(n+(k+1)),.seq (.code (.single fall))
    (.seq e (.code ((g back).trans (.single jump)))),h,w,f.trans s,b,by omega⟩

end DFVS.Flat.Back
