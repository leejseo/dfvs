import BackCompression
import Budgets

/-! # Reading a saved arc interval from the reverse cursor -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg At Segment)
open Slots (width Words)
open Induce (Mem)
open Indexed (Mask oracleFree)
open WorkMemory (pair)
open Ascent (slot)
open Restoration (other)

variable {V : Type} {d : Indexed.Data V} {q k i j h len n : ℕ} {key : V → ℕ} {v : V}
    {x y : Data R} {M A : Mem}

structure Info (x : Data R) (q k n len : ℕ) : Prop where
  cap : x.regs 48 = q
  budget : x.regs 49 = k
  count : x.regs 50 = n
  bits : x.regs 52 = width q
  size : x.regs 53 = len
  stride : x.regs 59 = Isolate.stride q
  zero : x.regs 60 = 0
  one : x.regs 61 = 1
  start : x.regs 62 = 10*q
  sum : x.regs 63 = 3*q

structure Cursor (x : Data R) (q k n len j i h : ℕ) : Prop extends Info x q k n len where
  trial : x.regs 54 = j
  ptr : x.regs 55 = 10*q+i
  archive : x.regs 56 = slot q i
  input : x.regs 57 = h
  dest : x.regs 58 = other q h

theorem Cursor.frame (c : Cursor x q k n len j i h) (f : Keep x y) :
    Cursor y q k n len j i h := by
  rcases c with ⟨⟨a,b,d,e,g,l,r,s,t,u⟩,m,o,p,v,w⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;> rw [f _ (by decide)] <;> assumption

def readArgs : List (Arg R) := [
  .copy 21 48,.copy 22 50,.bin .add 24 56 61,.copy 25 52,.copy 26 58,.copy 27 54,
  .load 23 56,.bin .sub 23 23 24,.const 20 2,.bin .div 23 23 20,.load 19 55]

theorem read (c : Cursor x q k d.vs.length len j i h) (mem : x.mem = pair (width q) M A)
    (hi : i ≤ q) (l : Restoration.Location q M key i d v) (hw : Words (width q) M) :
    ∃ y, (Segment.assignments readArgs).RunsTo (width q+1) x y 11 ∧
      Keep x y ∧ y.mem = pair (width q) M A ∧
      LinkTrial.Input (low (m:=16) y) d q (slot q i+1) (other q h) j ∧ y.regs 19 = key v := by
  have hv := l.vol
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hb := (WorkTransfer.room hq).mono (Nat.le_succ _)
  have room := Ascent.room hq hi
  have pos := room.2.of_le (show 10*q+i ≤ 11*q by omega)
  have stop : M (slot q i) = slot q i+1+2*d.es.length :=
    (Block.holdsList_cons_iff.mp l.arcs).1
  have hs := hw (slot q i)
  rw [stop] at hs
  have hf := hs.mono (Nat.le_succ _)
  have head : x.mem (slot q i) = slot q i+1+2*d.es.length := by
    rw [mem,WorkMemory.low room.1,stop]
  have val : x.mem (10*q+i) = key v := by rw [mem,WorkMemory.low pos,l.pivot]
  have ok : Arg.Safe (width q+1) x readArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,readArgs,Function.update,c.archive,
      c.one,head]
    repeat' first | constructor | exact hf.of_le (by omega) | exact hb.of_le (by omega)
  refine ⟨_,Segment.assign ok,Keep.assign (by decide),by rw [Arg.mem,mem],?_,?_⟩
  · constructor <;> simp [low,Arg.eval,Arg.value,Arg.assign,Arg.dest,readArgs,Function.update,
      c.archive,c.one,head,c.cap,c.count,c.bits,c.dest,c.trial,Fin.castAdd]
  · simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,readArgs,Function.update,c.ptr,val]

end DFVS.Flat.Back
