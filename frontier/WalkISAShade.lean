import WalkISAFrame

/-! # From the color routines to a fixed instruction segment -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open ResidentISA (Header Keep)
open Indexed (Mask)
open Induce (Mem)
open Shade (config atPC Bank)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ}
    {M N : Mem} {w q t i s a : ℕ} {x y z : Data 108} {X : Mask V}

def tintArgs (write : Bool) : List (Arg 108) := [
  .const 0 0, .const 1 1, .const 15 2, .copy 12 94, .const 7 8, .bin .mul 7 7 12,
  .bin .mul 8 15 95, .bin .add 8 7 8, .copy 2 (if write then 8 else 7),
  .const 3 0, .const 4 0, .const 5 0, .const 6 0,
  .const 9 24, .bin .mul 9 9 12, .bin .mul 15 101 12, .bin .add 9 9 15,
  .copy 10 102, .copy 11 104, .const 13 22, .bin .mul 13 13 12, .const 14 0]

def tint (write : Bool) := Link.call (Layout.low (by decide : 14+2 ≤ 108))
  (tintArgs write) Shade.program (if write then 0 else 17) 0

theorem tint_good (write : Bool) : (tint write).Good :=
  Link.call_good _ _ Shade.fixed.2 _ _

structure Paint (y : Data 108) (d : Indexed.Data V) (q i s a : ℕ) : Prop extends Header y d q where
  lev : y.regs 101 = i
  size : y.regs 102 = s
  first : y.regs 104 = a

def brush (write : Bool) (M : Mem) (c : Shade.Config) :=
  Bank.mk M (if write then c.stop else 8*c.q) 0 0 0 0

set_option maxHeartbeats 1100000 in
theorem tint_run {write : Bool} (s₀ : Paint y d q i s a)
    (hv : d.vol ≤ q) (hi : i ≤ q) (hw : width q ≤ w)
    (e : let c := config q d.vs.length i s a
         ((brush write y.mem c).data c).Bounded (width q) ∧
           ∃ z, Shade.Run (width q) c (if write then 0 else 17) (brush write y.mem c)
             (if write then 16 else 30) z t ∧ z.mem = N ∧
             step (width q) Shade.program (atPC c (if write then 16 else 30) z) = .halt 0) :
    ∃ z, Run (tint write) w y z (24+2*(t+1)) ∧ z.mem = N := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have bound := (NetMasks.room hq).mono hw
  have size := Shade.range hq hi
  unfold Indexed.Data.vol at hv
  have small : 42*(q*q) ≤ Pivot.base q := by unfold Pivot.base; omega
  have ok : Arg.Safe w y (tintArgs write) := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,tintArgs,Function.update,
      s₀.volume,s₀.vertices,s₀.lev]
    repeat' first | apply And.intro | exact bound.of_le (by omega)
  let c := config q d.vs.length i s a
  let b := brush write y.mem c
  let L := Layout.low (by decide : 14+2 ≤ 108)
  have reg (j : Fin 14) : (Arg.eval y (tintArgs write)).regs (L.reg j) = (b.data c).regs j := by
    cases write <;> fin_cases j <;> first | rfl | simp [b,c,brush,config,Bank.data,L,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,tintArgs,Function.update,s₀.volume,s₀.vertices,s₀.lev,
      s₀.size,s₀.first]
  obtain ⟨hx,x,go,mem,stop⟩ := e
  have view : Link.View L (width q) 0 (b.data c) (Arg.eval y (tintArgs write)) :=
    ⟨reg,rfl,fun _ _ => by rw [Nat.zero_add,Arg.mem]; rfl⟩
  obtain ⟨z,run,post⟩ := Link.invoke (by simp [Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hw] :
    0+2^width q ≤ 2^w) Shade.fixed.2.2 ok hx view go stop 0
  rw [Link.ticks,show (tintArgs write).length = 22 from rfl,
    show 22+2*(t+1)+2 = 24+2*(t+1) by omega] at run
  refine ⟨z,⟨run,?_⟩,(post.native rfl hx go).trans mem⟩
  intro j hj
  unfold ResidentISA.saved at hj
  apply post.away j (by omega) (by change j ≠ 15; omega)
  · intro i eq
    have he := congrArg Fin.val eq
    simp only [L,Layout.low] at he; omega
  intro a ha
  have hs : a.dest.val < 16 := (show ∀ a ∈ tintArgs write, a.dest.val < 16 by simp [tintArgs,Arg.dest]) a ha
  omega

end DFVS.Flat.WalkISA
