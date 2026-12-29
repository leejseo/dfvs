import LinkTrial

/-! # Returning the guess status and both cardinalities -/
namespace DFVS.Flat.LinkTrial
open Cslib.WordRAM
open Link (Arg Segment Layout)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask diff)
open GuessGuard (Bank Run status flag)
open private test skip from GuessGuard

private theorem finishAt (x : Bank) (w : ℕ) :
    ∃ pc t, t+1 ≤ 4 ∧ Run w 14 x pc x t ∧
      step w GuessGuard.program ⟨pc,x.data⟩ = .halt (flag x.j x.count x.rest x.bad) := by
  have reject : step w GuessGuard.program ⟨19,x.data⟩ = .halt 0 :=
    step_halt (i := 0) (s := ⟨19,x.data⟩) rfl
  by_cases hc : 0 < x.bad
  · have go : Run w 14 x 19 x 1 := test (.lt 0 10) 19 rfl hc (.refl _)
    rw [flag,if_neg (by omega)]
    exact ⟨_,_,by decide,go,reject⟩
  by_cases hj : x.j < x.count
  · have go : Run w 14 x 19 x 2 :=
      skip (.lt 0 10) 19 rfl hc (test (.lt 7 8) 19 rfl hj (.refl _))
    rw [flag,if_neg (by omega)]
    exact ⟨_,_,by decide,go,reject⟩
  rw [flag,if_pos (by omega)]
  by_cases hm : x.rest = 0
  · have go : Run w 14 x 18 x 3 := skip (.lt 0 10) 19 rfl hc
      (skip (.lt 7 8) 19 rfl hj (test (.eq 9 0) 18 rfl hm (.refl _)))
    rw [if_pos hm]
    exact ⟨_,_,le_rfl,go,step_halt (i:=1) rfl⟩
  have go : Run w 14 x 17 x 3 := skip (.lt 0 10) 19 rfl hc
    (skip (.lt 7 8) 19 rfl hj (skip (.eq 9 0) 18 rfl hm (.refl _)))
  rw [if_neg hm]
  exact ⟨_,_,le_rfl,go,step_halt (i:=2) rfl⟩

variable {V : Type} {d : Indexed.Data V} {q i j g : ℕ} {M N A : Mem}
    {y z : Data 48} {key : V → ℕ} {W I : Mask V}

def guardArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.const 2 2,.copy 3 29,.copy 4 30,.copy 5 26,.copy 6 28,.copy 7 27,
  .const 8 0,.const 9 0,.const 10 0,.const 11 0,.const 12 0,.const 13 0,.const 14 0,.const 15 0]

def guardLayout := Layout.low (by decide : 15+2 ≤ 48)
def check := Link.call guardLayout guardArgs GuessGuard.program 0 31

theorem check_good : check.Good := Link.call_good _ _ GuessGuard.fixed.2 _ _

theorem guardView (h : Header y d q i g j) (mem : y.mem = pair (width q) M A) :
    Link.View guardLayout (width q) 0 (GuessGuard.entry M d q g j).data (Arg.eval y guardArgs) := by
  refine ⟨?_,rfl,?_⟩
  · intro r
    fin_cases r <;> simp [guardLayout,Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,
      guardArgs,Function.update,GuessGuard.entry,Bank.data,h.diag,h.stop,h.mask,h.result,h.budget]
  · intro a ha
    rw [Nat.zero_add,Arg.mem,mem,WorkMemory.low ha]; rfl

structure Status (y : Data 48) (d : Indexed.Data V) (W I : Mask V) (j : ℕ) : Prop where
  zero : y.regs 0 = 0
  one : y.regs 1 = 1
  count : y.regs 8 = (d.card I).val
  rest : y.regs 9 = (d.card (diff W I)).val
  result : y.regs 31 = status d W j I

set_option maxHeartbeats 800000 in
theorem runCheck (h : Header y d q i g j) (mem : y.mem = pair (width q) M A)
    (hm : Words (width q) M) (hv : d.vol ≤ q) (hg : g+q ≤ 3*q) (hj : j ≤ q)
    (t : GuessGuard.Prepared q M N key d W g j I) :
    ∃ z n, check.RunsTo (width q+1) y z n ∧ n ≤ 2*GuessGuard.ram d + 18 ∧
      z.mem = pair (width q) N A ∧ Status z d W I j ∧ Keeps y z := by
  obtain ⟨p,a,b,c,go⟩ := t.trace
  let e := 8*q+2*d.vs.length
  let x : Bank := ⟨N,e,e,g,5*q,j,(d.card I).val,(d.card (diff W I)).val,
    (d.card (diff I W)).val,p,a,b,c⟩
  obtain ⟨pc,n,ht,last,halt⟩ := finishAt x (width q)
  have hx := GuessGuard.bounded (j:=j) hm hv hg hj (.refl _)
  have ok : Arg.Safe (width q+1) y guardArgs := by
    have f : Fits (width q+1) 2 := by
      have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
      exact ((WorkTransfer.room hq).of_le (by omega)).mono (by omega)
    simp [Arg.Safe,guardArgs,Arg.safe,Arg.value,f,fits_one,fits_zero]
  have rm : 0+2^width q ≤ 2^(width q+1) := by rw [pow_succ]; omega
  obtain ⟨z,r,u⟩ := Link.invoke rm GuessGuard.fixed.2.2 ok hx
    (guardView h mem) (go.trans last) halt 31
  refine ⟨z,_,r,?_,lower u mem rfl,⟨word u 0 (by decide),word u 1 (by decide),
    word u 8 (by decide),word u 9 (by decide),u.reg⟩,
    frame u (by decide) (by decide) (by decide) (by decide)⟩
  simp only [Link.ticks,GuessGuard.ram,show guardArgs.length = 16 by rfl]
  omega

end DFVS.Flat.LinkTrial
