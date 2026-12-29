import BackBank

/-! # Returning a mask to the current bank or to the join -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask)
variable {V : Type} {d : Indexed.Data V} {q k len s t : ℕ} {key : V → ℕ}
    {x y : Data R} {M N A : Mem} {Y : Mask V}

def copyArgs : List (Arg R) := [
  .const 0 1,.const 1 8,.bin .mul 1 1 48,.bin .add 2 50 50,.bin .add 2 1 2,
  .copy 3 17,.copy 4 18,.const 5 0,.const 6 0,.const 7 0,.const 8 0]

def copy := Link.call (Layout.low (by decide : 8+2 ≤ R)) copyArgs Scatter.program 0 47

theorem copy_good : copy.Good := Link.call_good _ _ Scatter.fixed.2 _ _

theorem scatter (c : Info x q k d.vs.length len) (mem : x.mem = pair (width q) M A)
    (hv : d.vol ≤ q) (hw : Words (width q) M)
    (hs : x.regs 17 = s) (ht : x.regs 18 = t) (ls : s ≤ 7*q) (lt : t ≤ 7*q)
    (a : Scatter.Copied (width q) M N key d Y q (8*q) s t) :
    ∃ z, copy.RunsTo (width q+1) x z (2*Restoration.deliverTime d+13) ∧
      z.mem = pair (width q) N A ∧ z.regs 47 = 1 ∧ Keep x z := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hb := WorkTransfer.room hq
  have hi := hb.mono (Nat.le_succ _)
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q+1) x copyArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,copyArgs,Function.update,c.cap,c.count]
    repeat' first | constructor | exact hi.of_le (by omega)
  have hx := Scatter.bounded (i:=8*q) (R:=q) (s:=s) (t:=t) (d:=d)
    hw (hb.of_le (by omega)) (hb.of_le (by omega)) (hb.of_le (by omega))
    (hb.of_le (by omega)) (.refl _)
  have reg (u : Fin 8) :
      (Arg.eval x copyArgs).regs ((Layout.low (by decide : 8+2 ≤ R)).reg u) =
        (Scatter.entry M d (8*q) s t).data.regs u := by
    fin_cases u <;> first | rfl | simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,copyArgs,
      Function.update,c.cap,c.count,hs,ht,Layout.low,Scatter.entry,Scatter.bank,Fin.ext_iff,R]
    all_goals omega
  obtain ⟨l,r,e,o⟩ := a.trace
  have stop : step (width q) Scatter.program ⟨9,l⟩ = .halt 1 := by
    rw [← o]; exact step_halt (s:=⟨9,l⟩) (i:=0) rfl
  obtain ⟨z,run,m,val,f⟩ := bank (out:=47) (by decide) (by decide) (by decide) (by decide)
    Scatter.fixed.2.2 ok mem hx reg rfl r stop
  change z.mem = pair _ l.mem A at m
  rw [e] at m
  rw [Link.ticks,show copyArgs.length = 11 from rfl,Nat.add_comm 11,Nat.add_assoc] at run
  exact ⟨z,run,m,val,f.keep⟩

end DFVS.Flat.Back
