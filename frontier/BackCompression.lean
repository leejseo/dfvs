import BackTrace

/-! # The compression call in a suspended frame -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg At Segment)
open Relocate (Reg Code left data)
open LinkTrial (Input Header)
open Slots (width Words)
open Induce (Mem)
open Indexed (Mask oracleFree)
open WorkMemory (pair)

variable {V : Type} {d : Indexed.Data V} {q a pc i g j b : ℕ} {key : V → ℕ} {W : Mask V}
    {Q : Code R} {x y z : Data R} {M N A : Mem}

def Keep (x y : Data R) := ∀ r : Fin R, 48 ≤ r.val → y.regs r = x.regs r

theorem Keep.trans (u : Keep x y) (v : Keep y z) : Keep x z :=
  fun r h => (v r h).trans (u r h)

theorem Keep.assign {as : List (Arg R)} (h : ∀ a ∈ as, a.dest.val < 48) :
    Keep x (Arg.eval x as) := by
  intro r hr
  apply Arg.away
  intro a m he
  have := h a m
  omega

theorem Keep.returned {p : ℕ} {args : List (Arg R)} {o : Fin R} {k w : ℕ}
    {u : Data p} {L : Link.Layout p R} (r : Link.Return L args o w 0 x u k y)
    (ho : o.val < 48) (ht : L.temp.val < 48) (hl : ∀ i, (L.reg i).val < 48)
    (ha : ∀ a ∈ args, a.dest.val < 48) : Keep x y := by
  intro i hi
  exact r.away i (by omega) (by omega) (fun j => by have := hl j; omega)
    (fun a m => by have := ha a m; omega)

theorem saved (x : Data R) (u : Data 48) : Keep x (data (left 48 (high x)) u) := by
  intro r hr
  rw [endReg _ _ _ hr]
  apply congrArg x.regs
  exact Fin.ext (show 48+(r.val-48) = r.val by omega)

def offset := LinkTrial.target (LinkCarry.site (0+LinkCarry.initial.size))

theorem offset_eq : offset = 430 := by
  rw [offset,LinkTrial.target_eq,LinkCarry.initSize]; rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem compress {K : ℕ} [Fintype V] [DecidableEq V] (p : At Q pc (compression.code pc))
    (h : Input (low (m:=16) x) d q i g j)
    (mem : x.mem = pair (width q) M A) (hv : d.vol ≤ q) (ha : Words (width q) A)
    (eq : x.regs 51 = K) (lim : (d.card W).val+j ≤ K) (hg : WorkTransfer.Source q i M key d) (hz : b ≠ 1)
    (c : Accumulator.Resume q key d W g j b M N) :
    ∃ z B n, Trace key q Q (pc+offset) K ⟨pc,x⟩ ⟨pc+compression.size,z⟩ n ∧
      z.mem = pair (width q) N B ∧ Words (width q) B ∧ Keep x z ∧
      z.regs 47 = Accumulator.flag (Reinsert.resume oracleFree d W j b).val ∧
      n ≤ Accumulator.charge d W j b := by
  obtain ⟨u,B,n,t,k,l,_,v,w⟩ := LinkCarry.execute
    (worker:=hole) lim (At.whole _) h mem hv ha hg hz c
  have go : Trace key q Q (pc+offset) K
      ⟨pc+0,data (left 48 (high (n:=48) x)) (low x)⟩
      ⟨pc+(0+compression.size),data (left 48 (high (n:=48) x)) u⟩ n :=
    lift (P:=(LinkCarry.enumerate hole).code 0) p t (high (n:=48) x) eq
  rw [together,Nat.add_zero,Nat.zero_add] at go
  refine ⟨_,B,n,go,k,l,saved x u,?_,w⟩
  exact (Relocate.read (left 48 (high x)) u 47).trans v

end DFVS.Flat.Back
