import LinkFinish

/-! # Control at the entry and exit of a ticket call -/
namespace DFVS.Flat.LinkTrial
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask diff)
open GuessGuard (status)
variable {V : Type} {d : Indexed.Data V} {q i j g : ℕ} {M N A B : Mem}
    {y z : Data 48} {key : V → ℕ} {I Y W : Mask V}

def empty := Segment.assignments ([] : List (Arg 48))

theorem idle (y : Data 48) (w : ℕ) : empty.RunsTo w y y 0 :=
  Segment.assign (args:=[]) trivial

def outgoing := send.seq (Segment.assignments setupArgs)
def incoming := Segment.choose (.eq 31 35) empty (merge 34)
def route (worker : Segment 48) :=
  Segment.choose (.eq 31 0) empty
    (Segment.choose (.eq 31 1) (merge 0) ((outgoing.seq worker).seq incoming))
def trial (worker : Segment 48) := check.seq (route worker)

theorem good {worker : Segment 48} (h : worker.Good) : (trial worker).Good :=
  check_good.seq (.choose _ (Segment.assignments_good _)
    (.choose _ (merge_good _) (((send_good.seq (Segment.assignments_good _)).seq h).seq
      (.choose _ (Segment.assignments_good _) (merge_good _)))))

set_option maxRecDepth 6000 in
theorem size (worker : Segment 48) : (trial worker).size = 397+worker.size := by
  change 58 + (1+(1+(265+worker.size+36)+1+34)+1+0) = _
  omega

theorem depart (h : Header y d q i g j) (mem : y.mem = pair (width q) M A)
    (hm : Words (width q) M) (ha : Words (width q) A) (hv : d.vol ≤ q)
    (hi : Fits (width q) (i+2*d.es.length)) (hj : j ≤ q) (s : Status y d W I j)
    (t : LinkTransfer.Sent q i (GuessWork.entry q i M A d) M A B key d I (diff W I)) :
    let H := (d.isolate I).val
    ∃ z, outgoing.RunsTo (width q+1) y z (2*LinkTransfer.time d I+24+7) ∧
      z.mem = pair (width q) M B ∧ Request z H q (H.card (diff W I)).val (j-(d.card I).val) ∧
      Keeps y z := by
  obtain ⟨u,r,e,v,k,c,f⟩ := runSend h mem hm ha hv hi hj s t
  obtain ⟨a,b,l⟩ := arrange (h.frame f) hv v k c
  exact ⟨_,r.seq a,by rw [Arg.mem,e],b,f.trans l⟩

def bit (x : Option (Mask V)) := x.isSome.toNat

theorem arrive (h : Header y d q i g j) (mem : y.mem = pair (width q) M A)
    (x : Option (Mask V)) (res : y.regs 31 = bit x)
    (base : y.regs 34 = 2^width q) (zero : y.regs 35 = 0)
    (t : GuessWork.Merge q (pair (width q) M A) (pair (width q) N A) key d I x) :
    ∃ z n, incoming.RunsTo (width q+1) y z n ∧ n ≤ 2*GuessUnion.cost d+14 ∧
      z.mem = pair (width q) N A ∧ z.regs 31 = bit x ∧ Keeps y z := by
  cases x with
  | none =>
    have e : (Cond.eq 31 35).Holds y := res.trans zero.symm
    exact ⟨y,_,(idle _ _).yes _ e,by omega,mem.trans (Eq.symm t),res,.refl y⟩
  | some Y =>
    obtain ⟨z,r,m,b,f⟩ := accept h mem base t
    have e : ¬(Cond.eq 31 35).Holds y := by
      change y.regs 31 ≠ y.regs 35; rw [res,zero]; exact Nat.one_ne_zero
    exact ⟨z,_,r.no _ e,by omega,m,b,f⟩

end DFVS.Flat.LinkTrial
