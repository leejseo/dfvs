import LinkMerge

/-! # The two answer branches and the residual parameters -/
namespace DFVS.Flat.LinkTrial
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (width)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask)
variable {V : Type} {d : Indexed.Data V} {q i j g b : ℕ} {M N A : Mem}
    {y : Data 48} {key : V → ℕ} {I Y W : Mask V}

theorem immediate (h : Header y d q i g j) (mem : y.mem = pair (width q) M A)
    (s : Status y d W I j) (t : GuessUnion.Written (width q) q 0 (5*q) M N key d I I) :
    ∃ z, (merge 0).RunsTo (width q+1) y z (2*GuessUnion.cost d+12) ∧
      z.mem = pair (width q) N A ∧ z.regs 31 = 1 ∧ Keeps y z := by
  obtain ⟨z,r,v,k,l,u⟩ := runMerge 0 h s.zero
    (fun a ha => by rw [mem,WorkMemory.low ha]) (Nat.le_succ _) t
  refine ⟨z,r,?_,v,k⟩
  funext a
  by_cases f : Fits (width q) a
  · rw [WorkMemory.low f,l _ f]
  rw [u _ f,mem]
  simp only [pair,if_neg (show ¬a < 2^width q from f)]

theorem accept (h : Header y d q i g j) (mem : y.mem = pair (width q) M A)
    (hb : y.regs 34 = 2^width q)
    (t : GuessUnion.Written (width q+1) q (2^width q) (5*q)
      (pair (width q) M A) (pair (width q) N A) key d I Y) :
    ∃ z, (merge 34).RunsTo (width q+1) y z (2*GuessUnion.cost d+12) ∧
      z.mem = pair (width q) N A ∧ z.regs 31 = 1 ∧ Keeps y z := by
  obtain ⟨z,r,v,k,l,u⟩ := runMerge 34 h hb (fun a _ => congrFun mem a) le_rfl t
  refine ⟨z,r,?_,v,k⟩
  funext a
  by_cases f : Fits (width q+1) a
  · exact l _ f
  rw [u _ f,mem]
  simp only [pair,if_neg (show ¬a < 2^width q from fun e => f (Fits.mono e (Nat.le_succ _)))]

structure Request (y : Data 48) (d : Indexed.Data V) (q h b : ℕ) : Prop where
  arcs : y.regs 31 = d.es.length
  budget : y.regs 32 = b
  count : y.regs 33 = h
  address : y.regs 34 = 2^width q
  zero : y.regs 35 = 0
  cap : y.regs 21 = q
  verts : y.regs 22 = d.vs.length
  bits : y.regs 25 = width q

def setupArgs : List (Arg 48) := [
  .const 34 1,.bin .shiftLeft 34 34 25,.const 35 0,.bin .sub 31 31 34,
  .bin .sub 31 31 30,.const 36 2,.bin .div 31 31 36]

theorem arrange (h : Header y d q i g j) (hv : d.vol ≤ q)
    (endPtr : y.regs 31 = LinkTransfer.endGraph q d I) (budget : y.regs 32 = b)
    (count : y.regs 33 = (d.card W).val) :
    (Segment.assignments setupArgs).RunsTo (width q+1) y (Arg.eval y setupArgs) 7 ∧
    Request (Arg.eval y setupArgs) (d.isolate I).val q ((d.isolate I).val.card W).val b ∧
    Keeps y (Arg.eval y setupArgs) := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw := (WorkTransfer.room hq).mono (Nat.le_succ _)
  have le := List.length_filter_le (fun e : V × V => !I e.1 && !I e.2) d.es
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q+1) y setupArgs := by
    have big : Fits (width q+1) (2^width q) := by
      unfold Fits; rw [pow_succ]; have := Nat.two_pow_pos (width q); omega
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,setupArgs,Function.update,
      h.bits,h.stop,endPtr,LinkTransfer.endGraph,WorkTransfer.shift,Nat.one_shiftLeft,big]
    repeat' first | constructor | exact hw.of_le (by omega)
  refine ⟨Segment.assign ok,⟨?_,budget,count,?_,rfl,h.cap,h.verts,h.bits⟩,?_⟩
  · simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,setupArgs,Function.update,h.bits,h.stop,
      endPtr,LinkTransfer.endGraph,WorkTransfer.shift,Nat.one_shiftLeft]
    omega
  · simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,setupArgs,Function.update,h.bits,Nat.one_shiftLeft]
  · intro a ha
    unfold saved at ha
    apply Arg.away
    simp [setupArgs,Arg.dest]
    omega

end DFVS.Flat.LinkTrial
