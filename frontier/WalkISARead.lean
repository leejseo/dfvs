import WalkISAJobs

/-! # Obtaining a block from its parent or the original forbidden set -/
namespace DFVS.Flat.WalkISA
open WalkBlock (Read)
open Cslib.WordRAM (step)
open Induce (Mem)
open Indexed (Mask)
open MaskLoad (Setup)
open Slots (Words BankAt GraphAt WritesIn Keep width)
open Shade (Labels slot config Run atPC)
variable {V : Type} {key : V → ℕ} {q i a : ℕ} {M N : Mem} {d : Indexed.Data V}
  {W L : Mask V} {P : ℕ → Mask V}

def reading (root : Bool) (i a : ℕ) : Job :=
  if root then { kind:=.root } else { kind:=.inner, depth:=i, arg:=a }

inductive Source (q : ℕ) (M : Mem) (key : V → ℕ) (W : Mask V) (i : ℕ) :
    Bool → (ℕ → Mask V) → Prop where
  | root : Source q M key W i true (fun _ => W)
  | inner {P : ℕ → Mask V} (hi : i ≤ q) (labels : Labels q i M key P) : Source q M key W i false P

variable {r : Bool} {h b : ℕ}

theorem Source.frame (e : Source q M key W i r P) (hn : Keys.Names key q)
    (hq : 0 < q) (keep : Keep M N (slot q i) (42*(q*q))) : Source q N key W i r P := by
  cases e with
  | root => exact .root
  | inner hi labels => exact .inner hi (labels.frame hn keep hi hq)

theorem get (k : Setup q M key d) (w : BankAt M key W (14*q)) (src : Source q M key W i r P)
    (ha : 1 ≤ a) (hu : a ≤ q) :
    ∃ N, Read q i a M N key d (P a) ∧ Acts q h b d M N (reading r i a) (64+36*d.vs.length) := by
  have hq := k.hq
  cases src with
  | root =>
    have := WalkState.big hq
    obtain ⟨N,n⟩ := WalkState.move (b:=22*q) k.hd k.hn k.hv k.hm k.hg w (.inl (by omega))
      (.inl (by omega)) (by omega) (by omega)
    refine ⟨N,⟨⟨k.hd,k.hn,k.hv,n.words,n.graph⟩,n.frame.widen le_rfl (by omega),n.result,.inl n⟩,?_⟩
    intro w y hw hy ym a₀
    have go := WalkISA.move k.hv k.hm (key:=key) (X:=W) (N:=N)
      (LinkGate.low 14) (LinkGate.low 22)
      (by simp [LinkGate.low,LinkGate.Addr.atQ]; omega)
      (by simp [LinkGate.low,LinkGate.Addr.atQ]; omega)
      (by simpa [LinkGate.low,LinkGate.Addr.atQ] using n)
    obtain ⟨z,act,m⟩ := go a₀.toHeader (narrow hw) hy ym
    refine ⟨z,_,act.trace,m,?_⟩
    unfold transfer LinkProject.copyTime
    omega
  | inner hi lab =>
    let c := config q d.vs.length i 0 a
    have small : d.vs.length ≤ q := by have := k.hv; unfold Indexed.Data.vol at this; omega
    obtain ⟨N,x,y,z,t,ht,run,fr,out,_⟩ := Shade.forwardScan (a:=c) (i:=8*q) (x:=0) (y:=0) (z:=0)
      d.vs k.hd.verts.nodup k.hn rfl (by simp [c,config]; omega) (by simp [c,config])
      ((NetMasks.room hq).of_le (by have := Shade.range hq hi; simp [c,config]; omega))
      k.hg.diagonal (P a) (lab a ha hu)
    have done : Shade.Run (width q) c 17 ⟨N,c.stop,0,x,y,z⟩ 30 ⟨N,c.stop,0,x,y,z⟩ 1 :=
      Shade.yes (.eq 2 8) 30 rfl rfl (.refl _)
    have ok := Shade.ready k.hm hq hi (Nat.zero_le q) hu _ (8*q) small (by omega)
    change WritesIn M N (22*q) (23*q) at fr
    have hv := k.hv
    have g : GraphAt N key d (8*q) := k.hg.frame (fun _ _ r =>
      fr _ (.inl (by have := Slots.length_le key d; omega)))
    refine ⟨N,⟨⟨k.hd,k.hn,k.hv,(run.bounded ok).2,g⟩,fr,fun v => out v (k.hd.verts.all v),
      .inr ⟨ok,_,_,run.trans done,rfl,Cslib.WordRAM.step_halt (i:=0) rfl,by omega⟩⟩,?_⟩
    intro w y hw hy ym a₀
    subst M
    obtain ⟨u,g,f⟩ := tint_run (write:=false) (t:=t+1) (N:=N) (q:=q) (i:=i) (s:=0) (a:=a)
      ⟨a₀.toHeader,a₀.depth,a₀.size,a₀.arg⟩ k.hv hi (narrow hw)
      ⟨ok,_,run.trans done,rfl,Cslib.WordRAM.step_halt (i:=0) rfl⟩
    exact ⟨u,_,g.trace,f,by omega⟩

end DFVS.Flat.WalkISA
