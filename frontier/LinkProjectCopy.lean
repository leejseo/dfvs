import LinkPathRun

/-! # Transfers between both sparse workspaces -/
namespace DFVS.Flat.LinkProject
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open LinkGate (Addr)
open Pivot (base)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {A : Mask V}
  {q k j : ℕ} {y z : Data 48} {N : Mem} {s t : Addr}

def copyArgs (s t : Addr) : List (Arg 48) := [
  .const 0 1, .copy 1 28, .copy 2 31, .const 8 0,
  .const 3 s.n, .bin .mul 3 3 27, .bin .add 3 (if s.top then 34 else 8) 3,
  .const 4 t.n, .bin .mul 4 4 27, .bin .add 4 (if t.top then 34 else 8) 4,
  .const 5 0, .const 6 0, .const 7 0]

def copy (s t : Addr) := Link.call (Layout.low (by decide : 8+2 ≤ 48))
    (copyArgs s t) Scatter.program 0 0

def copyTime (d : Indexed.Data V) := 18*d.vs.length+19

theorem copy_good (s t : Addr) : (copy s t).Good := Link.call_good _ _ Scatter.fixed.2 _ _

set_option maxHeartbeats 750000 in
theorem scatter (h : Loc y d q k j) (hv : d.vol ≤ q) (words : Words (width q) y.mem)
    (hs : s.atQ q+q ≤ base q+180*q) (ht : t.atQ q+q ≤ base q+180*q)
    (c : CutLoad.Copy q y.mem N key d A (s.atQ q) (t.atQ q)) :
    ∃ z, (copy s t).RunsTo (width q) y z (copyTime d) ∧ Loc z d q k j ∧
      Words (width q) z.mem ∧ z.mem = N := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have ls := Nat.le_mul_of_pos_right s.n hq
  have lt := Nat.le_mul_of_pos_right t.n hq
  unfold Addr.atQ at hs ht
  have ok : Arg.Safe (width q) y (copyArgs s t) := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,copyArgs,Function.update,h.volume,h.base,apply_ite]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := Scatter.entry y.mem d (8*q) (s.atQ q) (t.atQ q)
  have hx : x.data.Bounded (width q) := by
    refine ⟨?_,words⟩
    intro r
    unfold Indexed.Data.vol at hv
    fin_cases r <;> apply hi.of_le <;> simp [x,Scatter.entry,Scatter.bank,Addr.atQ] <;> omega
  have reg (r : Fin 8) :
      (Arg.eval y (copyArgs s t)).regs ((Layout.low (by decide : 8+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,Scatter.entry,Scatter.bank,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,copyArgs,Function.update,h.volume,h.diag,h.arcpos,h.base,apply_ite,Addr.atQ]
  obtain ⟨m,go,mem,val⟩ := c.trace
  have stop : step (width q) Scatter.program ⟨9,m⟩ = .halt 1 := by
    rw [step_halt (s := ⟨9,m⟩) (i := 0) rfl]; exact congrArg Outcome.halt val
  obtain ⟨z,run,_,hm,fr⟩ := Link.native (limit := 26) (by decide : 8+2 ≤ 48) (by decide)
    (by simp [copyArgs,Arg.dest]) Scatter.fixed.2.2 ok hx reg rfl rfl go stop 0
  have eq : z.mem = N := hm.trans mem
  rw [Link.ticks,show (copyArgs s t).length = 13 from rfl,show 13+2*(9*d.vs.length+1+1)+2 =
    copyTime d by unfold copyTime; omega] at run
  exact ⟨z,run,h.frame (by decide) fr,eq.symm ▸ c.fits words (hi.of_le (by omega)),eq⟩

end DFVS.Flat.LinkProject
