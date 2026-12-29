import GateFilter

/-!
# A witness callback with a resident candidate

Bank 6q is the current candidate. Bank 7q is the saved answer.
Both banks, the diagonals, the saved arcs and the terminal key list
are protected throughout the side and reachability computations.
-/
namespace DFVS.Flat.GateLive
open Cslib.WordRAM
open Slots (GraphAt Words Keep BankAt width)
open Induce (Mem)
open Pivot (base)
open Indexed (Mask zero)
open CutPath (boundaryCost)

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ}
  {M N P : Mem} {A B W S T U R X I D : Mask V} {q p m j : ℕ}

def Safe (q : ℕ) (M N : Mem) := Keep M N (6*q) (base q)

theorem Safe.trans (h : Safe q M N) (k : Safe q N P) : Safe q M P := Keep.trans h k

omit [Fintype V] [DecidableEq V] in
theorem Safe.bank (h : Safe q M N) (hn : Keys.Names key q) (x : BankAt M key B (6*q)) :
    BankAt N key B (6*q) := by
  intro v
  have := hn.lt v
  have := Pivot.low (show 0 < q by omega)
  exact (h _ (by omega) (by omega)).trans (x v)

theorem far_safe
    (hn : Keys.Names key q) (h : FarSide.Computed q M N key d W S T U p I D) :
    Safe q M N ∧ BankAt N key D (5*q) := by
  obtain ⟨P,flow,last⟩ := h.trace
  obtain ⟨X,Y,k,ok,z,built,fwd,bit,rev⟩ := flow.trace
  obtain ⟨X₁,X₂,X₃,a,b,c,e⟩ := built.trace
  obtain ⟨Y₁,zero,first⟩ := fwd.calls
  have hi : Keep X₁ N (5*q) (base q) := by
    have pre : Keep X₁ Y (5*q) (base q) := by
      unfold NetBuild.wireBase at *
      exact (b.frame.keep (.inl le_rfl)).trans ((c.frame.keep (.inl (by omega))).trans
        ((e.frame.keep (.inl (by omega))).trans
          ((zero.frame.keep (.inl (by omega))).trans (fun i _ hi => first.frame i (.inl (by omega))))))
    have tail : Keep Y P (5*q) (base q) := by
      split at rev
      · obtain ⟨Z,r,flag,copy,_,run⟩ := rev
        exact (copy.frame.keep (.inl (by omega))).trans (fun i _ hi => run.frame i (.inl (by omega)))
      · rw [rev]; exact Keep.refl _ _ _
    apply (pre.trans tail).trans
    split at last
    · exact last.frame.keep (.inr (by omega))
    · rw [last]; exact Keep.refl _ _ _
  refine ⟨(a.frame.keep (.inr (show 6*q ≤ 6*q from le_rfl))).trans
    (hi.sub (by omega) le_rfl),?_⟩
  intro v
  have small := hn.lt v
  have := Nat.le_mul_of_pos_left q (show 0 < q by omega)
  exact (hi _ (by omega) (by unfold base; omega)).trans (a.dropped v)


omit [Fintype V] in
theorem inspect_safe (h : CutPath.Inspected q M N key d A D j) : Safe q M N := by
  obtain ⟨P,t,r⟩ := h.trace
  exact (t.frame.keep (.inl le_rfl)).trans (r.frame.keep (.inr le_rfl))

theorem path_safe (hn : Keys.Names key q)
    (go : CutPath.Trace q key d W S T U p m I D j M N) : Safe q M N := by
  induction m generalizing M N I D j with
  | zero => exact (far_safe hn go).1
  | succ m ih =>
    obtain ⟨P,f,t⟩ := go
    have h := (far_safe hn f).1
    split at t
    · rw [t]; exact h
    obtain ⟨R,r,k⟩ := t
    have y := h.trans (inspect_safe r)
    split at k
    · rw [k]; exact y
    exact y.trans (ih k)

theorem walkStable (r : WalkReach.Computed q M N key d S X) : Safe q M N := by
  obtain ⟨P,Y,ok,z,b,f,_,_,n⟩ := r.trace
  obtain ⟨A,B,C,s,x,nodes,wires⟩ := b.trace
  obtain ⟨Z,clear,call⟩ := f.calls
  intro i lo hi
  have h : i < NetBuild.wireBase q := by unfold NetBuild.wireBase; omega
  exact (n.frame i (.inr (by omega))).trans ((call.frame i (.inl (by omega))).trans
    ((clear.frame i (.inl (by omega))).trans ((wires.frame i (.inl h)).trans
      ((nodes.frame i (.inl hi)).trans
        ((x.frame i (.inr (by omega))).trans (s.frame i (.inr (by omega))))))))


open GateWitness (value answer projected)

structure Checked (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (B R : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  stable : Safe q M N
  result : (d.subset B R).val = !(CutPick.pivot d B R).isSome
  trace : ∃ L H,
    Scatter.Copied (width q) M L key d R q (8*q) 0 (5*q) ∧
    Scatter.Copied (width q) L H key d B q (8*q) (6*q) (base q) ∧
    CutPick.Picked q H N key d B R 0

theorem subset (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (hr : BankAt M key R 0) (hb : BankAt M key B (6*q)) : ∃ N, Checked q M N key d B R := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have low := Pivot.low hq
  have hw : Fits (width q) (base q+q) := (NetMasks.room hq).of_le (by unfold base; omega)
  have hi : 8*q+2*d.vs.length ≤ base q := by unfold Indexed.Data.vol at hv; omega
  have he := hw.of_le (show 8*q+2*d.vs.length ≤ base q+q by omega)
  have hf := hw.of_le (show 0+q ≤ base q+q by omega)
  obtain ⟨L,l⟩ := Scatter.copy (t := 5*q) hd hn.lt hn.inj (.inl (by omega)) (.inr (by omega))
    he hf (hw.of_le (by omega)) hg.diagonal hr
  have lg : GraphAt L key d (8*q) :=
    Block.HoldsList.frame hg fun _ a _ => l.frame _ (.inr (by omega))
  have bl : BankAt L key B (6*q) := by
    intro v
    exact (l.frame _ (.inr (by omega))).trans (hb v)
  have wl := l.fits hm (hw.of_le (by omega))
  obtain ⟨H,h⟩ := Scatter.copy (t := base q) hd hn.lt hn.inj (.inl (by omega)) (.inl hi)
    he (hw.of_le (by omega)) hw lg.diagonal bl
  have hg' : GraphAt H key d (8*q) :=
    Block.HoldsList.frame lg fun _ _ a => h.frame _ (.inl (by have := Slots.length_le key d; omega))
  have r : BankAt H key R (5*q) := by
    intro v
    have := hn.lt v
    exact (h.frame _ (.inl (by omega))).trans
      (l.written v)
  obtain ⟨N,n⟩ := CutPick.execute hn hv (h.fits wl (hw.of_le (by omega))) hg' h.written r 0
  refine ⟨N,n.words,n.graph,?_,GateWitness.subset_eq hd B R,L,H,l,h,n⟩
  intro i a b
  exact (n.frame _ (.inr (by omega))).trans ((h.frame _ (.inl b)).trans
    (l.frame _ (.inr (by omega))))


structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W S T : Mask V) (p : ℕ) (B : Mask V) (j : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  stable : Safe q M N
  input : BankAt M key B (6*q)
  result : (d.witness W S T p B j).val = answer d S B (d.side W S T zero p j).val
  trace : ∃ P, CutPath.Computed q M P key d W S T zero p (2*p) zero zero j ∧
    match (d.side W S T zero p j).val with
    | none => N = P
    | some a => ∃ H L,
      RegionStage.Stage q key d P H (base q) (boundaryCost d) (d.boundary a).val ∧
      WalkReach.Computed q H L key d S (d.boundary a).val ∧
      Checked q L N key d B (projected d S a)

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hp : p ≤ 2*q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (W S T : Mask V)
    (hb : BankAt M key B (6*q)) (j : ℕ) : ∃ N, Computed q M N key d W S T p B j := by
  obtain ⟨P,f⟩ := CutPath.executeWide hd hn hv hp hm hg W S T zero (2*p) zero zero j
  have fp := path_safe hn f.trace
  cases hz : (d.side W S T zero p j).val with
  | none => exact ⟨P,f.words,f.graph,fp,hb,value hd W S T p B j,P,f,by rw [hz]⟩
  | some a =>
    have low := Pivot.low (lt_of_lt_of_le (Nat.succ_pos _) hv : 0 < q)
    obtain ⟨H,h⟩ := RegionStage.applyGate (c := base q) hd hn hv f.words f.graph .boundary
      (f.result a hz) (f.result a hz) (by omega) (by omega) le_rfl
      (by unfold RegionStage.base; omega) (Gates.boundary hd a)
    obtain ⟨L,l⟩ := WalkReach.execute hd hn hv h.words h.graph S (d.boundary a).val
    have st : Safe q P H := h.frame.keep (.inl le_rfl)
    have z := (fp.trans st).trans (walkStable l)
    obtain ⟨N,n⟩ := subset hd hn hv l.words l.graph l.result (z.bank hn hb)
    exact ⟨N,n.words,n.graph,z.trans n.stable,hb,
      value hd W S T p B j,P,f,by rw [hz]; exact ⟨H,L,h,l,n⟩⟩



end DFVS.Flat.GateLive
