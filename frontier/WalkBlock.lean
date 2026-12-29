import ShadeColor
import MaskLoad

/-! # Obtaining a block from its parent or the original forbidden set -/
namespace DFVS.Flat.WalkBlock
open Cslib.WordRAM (step)
open Induce (Mem)
open Indexed (Mask)
open MaskLoad (Setup)
open Slots (Words BankAt GraphAt WritesIn Keep width)
open Shade (Labels slot config Run atPC)
variable {V : Type} {key : V → ℕ} {q i a : ℕ} {M N : Mem} {d : Indexed.Data V}
  {W L : Mask V} {P : ℕ → Mask V}

inductive Source (q : ℕ) (M : Mem) (key : V → ℕ) (W : Mask V) (i : ℕ) :
    (ℕ → Mask V) → Prop where
  | root : Source q M key W i (fun _ => W)
  | inner {P : ℕ → Mask V} (hi : i ≤ q) (labels : Labels q i M key P) : Source q M key W i P

theorem Source.frame (e : Source q M key W i P) (hn : Keys.Names key q)
    (hq : 0 < q) (keep : Keep M N (slot q i) (42*(q*q))) : Source q N key W i P := by
  cases e with
  | root => exact .root
  | inner hi labels => exact .inner hi (labels.frame hn keep hi hq)

structure Read (q i a : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (L : Mask V) : Prop where
  output : Setup q N key d
  frame : WritesIn M N (22*q) (23*q)
  result : BankAt N key L (22*q)
  trace : WalkState.Moved q M N key d L (14*q) (22*q) ∨
    let c := config q d.vs.length i 0 a
    let b := Shade.Bank.mk M (8*q) 0 0 0 0
    (b.data c).Bounded (width q) ∧ ∃ z t, Run (width q) c 17 b 30 z t ∧
      z.mem = N ∧ step (width q) Shade.program (atPC c 30 z) = .halt 0 ∧
      t+1 ≤ 12*d.vs.length+2

theorem get (k : Setup q M key d) (w : BankAt M key W (14*q)) (src : Source q M key W i P)
    (ha : 1 ≤ a) (hu : a ≤ q) :
    ∃ N, Read q i a M N key d (P a) := by
  have hq := k.hq
  cases src with
  | root =>
    have := WalkState.big hq
    obtain ⟨N,n⟩ := WalkState.move (b:=22*q) k.hd k.hn k.hv k.hm k.hg w (.inl (by omega))
      (.inl (by omega)) (by omega) (by omega)
    exact ⟨N,⟨k.hd,k.hn,k.hv,n.words,n.graph⟩,n.frame.widen le_rfl (by omega),n.result,.inl n⟩
  | inner hi lab =>
    let c := config q d.vs.length i 0 a
    have small : d.vs.length ≤ q := by have := k.hv; unfold Indexed.Data.vol at this; omega
    obtain ⟨N,x,y,z,t,ht,run,fr,out,_⟩ := Shade.forwardScan (a:=c) (i:=8*q) (x:=0) (y:=0) (z:=0)
      d.vs k.hd.verts.nodup k.hn rfl (by simp [c,config]; omega) (by simp [c,config])
      ((NetMasks.room hq).of_le (by have := Shade.range hq hi; simp [c,config]; omega))
      k.hg.diagonal (P a) (lab a ha hu)
    have done : Run (width q) c 17 ⟨N,c.stop,0,x,y,z⟩ 30 ⟨N,c.stop,0,x,y,z⟩ 1 :=
      Shade.yes (.eq 2 8) 30 rfl rfl (.refl _)
    have ok := Shade.ready k.hm hq hi (Nat.zero_le q) hu _ (8*q) small (by omega)
    change WritesIn M N (22*q) (23*q) at fr
    have hv := k.hv
    have g : GraphAt N key d (8*q) := k.hg.frame (fun _ _ r =>
      fr _ (.inl (by have := Slots.length_le key d; omega)))
    exact ⟨N,⟨k.hd,k.hn,k.hv,(run.bounded ok).2,g⟩,fr,fun v => out v (k.hd.verts.all v),
      .inr ⟨ok,_,_,run.trans done,rfl,Cslib.WordRAM.step_halt (i:=0) rfl,by omega⟩⟩

end DFVS.Flat.WalkBlock
