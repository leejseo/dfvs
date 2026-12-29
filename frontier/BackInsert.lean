import BackBank

/-! # Inserting the current vertex and returning the test bit -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask)
open Restoration (other flag)
open Ascent (slot)
open Reinsert (program Bank Run insertEntry size insertTime)
open private skip test from Reinsert
variable {V : Type} [DecidableEq V] {d : Indexed.Data V} {q k i j h len n : ℕ} {key : V → ℕ} {v : V}
    {x y : Data R} {M N A : Mem} {X : Mask V}

def insertArgs : List (Arg R) := [
  .const 0 0,.const 1 1,.const 2 8,.bin .mul 2 2 48,.bin .add 3 50 50,.bin .add 3 2 3,
  .copy 4 57,.copy 5 58,.copy 6 54,.copy 7 19,.const 8 0,.const 9 0,.const 10 0,
  .const 11 0,.const 12 1,.const 13 0]

def insert := Link.call (Layout.low (by decide : 13+2 ≤ R)) insertArgs program 0 47

theorem insert_good : insert.Good := Link.call_good _ _ Reinsert.fixed.2 _ _

theorem testBit (a : Reinsert.Prepared (width q) M N key d X v (8*q) h (other q h) j) :
    ∃ z, Runs (width q) program ⟨0,(insertEntry M d (8*q) h (other q h) j (key v)).data⟩ z
      (12*d.vs.length+2*Reinsert.size d X v+1+2) ∧ z.data.mem = N ∧
      step (width q) program z = .halt (flag d X v j) := by
  obtain ⟨a,b,r,go⟩ := a.trace
  let e := 8*q+2*d.vs.length
  let y : Bank := ⟨N,e,e,h,other q h,j,key v,Reinsert.size d X v,a,b,r,1⟩
  unfold flag
  split
  next hc =>
    have finish : Run (width q) 19 y 21 y 2 := by
      refine skip (.eq 12 0) 23 rfl (by decide : (1:ℕ) ≠ 0) ?_
      exact skip (.lt 6 8) 22 rfl (Nat.not_lt.mpr hc) (.refl _)
    exact ⟨_,go.trans finish,rfl,step_halt (s:=⟨21,y.data⟩) (i:=1) rfl⟩
  next hc =>
    have finish : Run (width q) 19 y 22 y 2 := by
      refine skip (.eq 12 0) 23 rfl (by decide : (1:ℕ) ≠ 0) ?_
      exact test (.lt 6 8) 22 rfl (Nat.lt_of_not_ge hc) (.refl _)
    exact ⟨_,go.trans finish,rfl,step_halt (s:=⟨22,y.data⟩) (i:=0) rfl⟩

set_option maxHeartbeats 700000 in
theorem inserting (c : Cursor x q k d.vs.length len j i h)
    (mem : x.mem = pair (width q) M A) (kn : Keys.Names key q)
    (hv : d.vol ≤ q) (hh : h = 0 ∨ h = q ∨ h = 2*q) (hj : j ≤ q)
    (hw : Words (width q) M) (p : x.regs 19 = key v)
    (a : Reinsert.Prepared (width q) M N key d X v (8*q) h (other q h) j) :
    ∃ z, insert.RunsTo (width q+1) x z (2*insertTime d X v+18) ∧
      z.mem = pair (width q) N A ∧ z.regs 47 = flag d X v j ∧ Unchanged x z := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hb := WorkTransfer.room hq
  have hi := hb.mono (Nat.le_succ _)
  have hg := (Restoration.other_range hq hh).2.1
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q+1) x insertArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,insertArgs,Function.update,c.cap,c.count]
    repeat' first | constructor | exact hi.of_le (by omega)
  have hx := Reinsert.insert_bounded (i:=8*q) (h:=h) (g:=other q h) (p:=key v) (j:=j) (d:=d)
    hw (hb.of_le (by omega)) (by omega) (by omega) (by have := kn.lt v; omega)
    (hb.of_le (by omega)) (hb.of_le (by omega)) (.refl _)
  have reg (u : Fin 13) :
      (Arg.eval x insertArgs).regs ((Layout.low (by decide : 13+2 ≤ R)).reg u) =
        (insertEntry M d (8*q) h (other q h) j (key v)).data.regs u := by
    fin_cases u <;> first | rfl | simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,insertArgs,
      Function.update,c.cap,c.count,c.input,c.dest,c.trial,p,Layout.low,insertEntry,Bank.data,Fin.ext_iff,R]
    all_goals omega
  obtain ⟨t,r,e,stop⟩ := testBit a
  obtain ⟨z,run,m,o,f⟩ := bank (out:=47) (by decide) (by decide) (by decide) (by decide)
    Reinsert.fixed.2.2 ok mem hx reg rfl r stop
  rw [e] at m
  rw [Link.ticks,show insertArgs.length = 16 from rfl] at run
  refine ⟨z,?_,m,o,f⟩
  unfold insertTime
  rw [show 2*(12*d.vs.length+2*Reinsert.size d X v+4)+18 =
    16+2*(12*d.vs.length+2*Reinsert.size d X v+1+2+1)+2 by omega]
  exact run

end DFVS.Flat.Back
