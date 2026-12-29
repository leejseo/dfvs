import Pool
import WalkReach
import CheckMask

/-!
# A terminal subset and a path witnessing its inclusion

The terminal subset is an indexed input stream. Reachability is
evaluated on the same isolated graph as the side query. Copy its
returned marks into the exclusion bank and reuse the pivot scanner to
test whether the terminal subset has an element missing from the marks.
-/
namespace DFVS.Flat.GateWitness
open Cslib.WordRAM
open Induce (Mem)
open Slots (Keep GraphAt BankAt Words width)
open Indexed (Mask Code zero)
open Pivot (base)
open CutStage (Stable)
open CutPath (Meter Paid boundaryCost)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {M N : Mem}
  {W S T X B R : Mask V} {q p j : ℕ}

structure Counted (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (X : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  stable : Stable q M N
  trace : Publish.Written q M N key d X 0 ∧
    CheckMask.Checked (width q) q 0 0 q N key d X X

theorem count (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (X : Mask V) :
    ∃ N, Counted q M N key d X := by
  have a := Publish.execute (g := 0) hm hd hn hv hg.diagonal (by omega) X
  have g : GraphAt (Slots.put M 0 q key d X) key d (8*q) :=
    Block.HoldsList.frame hg (fun _ l _ => a.frame _ (.inr (by omega)))
  exact ⟨_,a.words,g,a.frame.keep (.inr (by omega)),a,
    CheckMask.executeSlots hn hv le_rfl a.words g a.result a.result (by omega) (by omega)⟩

def countMeter (d : Indexed.Data V) (X : Mask V) : Meter :=
  ⟨0,(d.card X).time,Publish.cost d+CheckMask.cost d⟩

theorem count_paid (d : Indexed.Data V) (X : Mask V) :
    Paid (countMeter d X) (d.card X).time (Publish.cost d+6*d.vs.length) := by
  refine ⟨Nat.zero_le _,le_rfl,?_⟩
  simp only [countMeter,CheckMask.cost,Publish.cost,Indexed.Data.time_card]
  omega

variable [Fintype V] [DecidableEq V]

theorem walkStable (r : WalkReach.Computed q M N key d S X) : Stable q M N := by
  obtain ⟨P,Y,ok,z,b,f,_,_,n⟩ := r.trace
  obtain ⟨A,B,C,s,x,nodes,wires⟩ := b.trace
  obtain ⟨Z,clear,call⟩ := f.calls
  intro i lo hi
  have h : i < NetBuild.wireBase q := by unfold NetBuild.wireBase; omega
  exact (n.frame i (.inr (by omega))).trans ((call.frame i (.inl (by omega))).trans
    ((clear.frame i (.inl (by omega))).trans ((wires.frame i (.inl h)).trans
      ((nodes.frame i (.inl hi)).trans
        ((x.frame i (.inr (by omega))).trans (s.frame i (.inr (by omega))))))))

theorem subset_eq (hd : d.Valid) (B R : Mask V) :
    (d.subset B R).val = !(CutPick.pivot d B R).isSome := by
  obtain ⟨a,b⟩ := hd.find (Indexed.diff B R)
  apply Bool.eq_iff_iff.mpr
  rw [hd.subset,CutPick.pivot]
  cases h : (d.find (Indexed.diff B R)).val with
  | none =>
    have := a h
    rw [Indexed.read_diff] at this
    exact ⟨fun _ => rfl,fun _ => Finset.sdiff_eq_empty_iff_subset.mp this⟩
  | some v =>
    have := b v h
    rw [Indexed.read_diff,Finset.mem_sdiff] at this
    exact ⟨fun sub => (this.2 (sub this.1)).elim,by simp⟩

def subsetCost (d : Indexed.Data V) :=
  2*(9*d.vs.length+2) + Publish.cost d + CutPick.cost d

omit [Fintype V] [DecidableEq V] in
theorem subset_paid (d : Indexed.Data V) (B R : Mask V) :
    subsetCost d ≤ 30*(d.subset B R).time := by
  rw [subsetCost,Publish.cost,CutPick.cost,Indexed.Data.time_subset]
  omega

structure Checked (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (B R : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  stable : Stable q M N
  result : (d.subset B R).val = !(CutPick.pivot d B R).isSome
  trace : ∃ L P H,
    Scatter.Copied (width q) M L key d R q (8*q) 0 (5*q) ∧
    Publish.Written q L P key d B 0 ∧
    Scatter.Copied (width q) P H key d B q (8*q) 0 (base q) ∧
    CutPick.Picked q H N key d B R 0

theorem subset (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (hr : BankAt M key R 0) (B : Mask V) : ∃ N, Checked q M N key d B R := by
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
  have x := Publish.execute (g := 0) (l.fits hm (hw.of_le (by omega))) hd hn hv lg.diagonal
    (by omega) B
  have pg : GraphAt (Slots.put L 0 q key d B) key d (8*q) :=
    Block.HoldsList.frame lg fun _ a _ => x.frame _ (.inr (by omega))
  obtain ⟨H,h⟩ := Scatter.copy (t := base q) hd hn.lt hn.inj (.inl (by omega)) (.inl hi)
    he hf hw pg.diagonal x.result
  have hg' : GraphAt H key d (8*q) :=
    Block.HoldsList.frame pg fun _ _ a => h.frame _ (.inl (by have := Slots.length_le key d; omega))
  have r : BankAt H key R (5*q) := by
    intro v
    have := hn.lt v
    exact (h.frame _ (.inl (by omega))).trans
      ((x.frame _ (.inr (by omega))).trans (l.written v))
  obtain ⟨N,n⟩ := CutPick.execute hn hv (h.fits x.words (hw.of_le (by omega))) hg' h.written r 0
  refine ⟨N,n.words,n.graph,?_,subset_eq hd B R,L,_,H,l,x,h,n⟩
  intro i a b
  exact (n.frame _ (.inr (by omega))).trans ((h.frame _ (.inl b)).trans
    ((x.frame _ (.inr (by omega))).trans (l.frame _ (.inr (by omega)))))


def projected (d : Indexed.Data V) (S A : Mask V) := (d.reach S (d.boundary A).val).val

def answer (d : Indexed.Data V) (S B : Mask V) : Option (Mask V) → Bool
  | none => false
  | some a => !(CutPick.pivot d B (projected d S a)).isSome

theorem value (hd : d.Valid) (W S T : Mask V) (p : ℕ) (B : Mask V) (j : ℕ) :
    (d.witness W S T p B j).val = answer d S B (d.side W S T zero p j).val := by
  rw [Indexed.Data.witness,Code.val_bind]
  cases (d.side W S T zero p j).val with
  | none => rfl
  | some a =>
    simp only [Code.val_bind,answer,projected,subset_eq hd]

structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W S T : Mask V) (p : ℕ) (B : Mask V) (j : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  stable : Stable q M N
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
    (B : Mask V) (j : ℕ) : ∃ N, Computed q M N key d W S T p B j := by
  obtain ⟨P,f⟩ := CutPath.executeWide hd hn hv hp hm hg W S T zero (2*p) zero zero j
  cases hz : (d.side W S T zero p j).val with
  | none => exact ⟨P,f.words,f.graph,f.stable,value hd W S T p B j,P,f,by rw [hz]⟩
  | some a =>
    have low := Pivot.low (lt_of_lt_of_le (Nat.succ_pos _) hv : 0 < q)
    obtain ⟨H,h⟩ := RegionStage.applyGate (c := base q) hd hn hv f.words f.graph .boundary
      (f.result a hz) (f.result a hz) (by omega) (by omega) le_rfl
      (by unfold RegionStage.base; omega) (Gates.boundary hd a)
    obtain ⟨L,l⟩ := WalkReach.execute hd hn hv h.words h.graph S (d.boundary a).val
    obtain ⟨N,n⟩ := subset hd hn hv l.words l.graph l.result B
    have st : Stable q P H := h.frame.keep (.inl le_rfl)
    exact ⟨N,n.words,n.graph,((f.stable.trans st).trans (walkStable l)).trans n.stable,
      value hd W S T p B j,P,f,by rw [hz]; exact ⟨H,L,h,l,n⟩⟩


def checkTime (d : Indexed.Data V) (S B A : Mask V) :=
  (d.boundary A).time + (d.reach S (d.boundary A).val).time +
    (d.subset B (projected d S A)).time

def checkMeter (d : Indexed.Data V) (S B A : Mask V) : Meter :=
  ⟨0,checkTime d S B A,boundaryCost d + WalkReach.charge d + subsetCost d⟩

theorem check_paid (d : Indexed.Data V) (S B A : Mask V) :
    Paid (checkMeter d S B A) (checkTime d S B A) 0 := by
  refine ⟨Nat.zero_le _,le_rfl,?_⟩
  have := WalkReach.charge_le d S (d.boundary A).val
  have := subset_paid d B (projected d S A)
  simp only [checkMeter,checkTime,CutPath.boundary_eq,Indexed.Data.time_boundary]
  omega

def meter (d : Indexed.Data V) (W S T : Mask V) (p : ℕ) (B : Mask V) (j : ℕ) : Meter :=
  let z := CutPath.side d W S T zero p j
  match (d.side W S T zero p j).val with
  | none => z
  | some a => z.add (checkMeter d S B a)

theorem paid (hd : d.Valid) (W S T : Mask V) (p : ℕ) (B : Mask V) (j : ℕ) :
    Paid (meter d W S T p B j) (d.witness W S T p B j).time 0 := by
  have h := CutPath.side_paid hd W S T zero p j
  rw [meter,Indexed.Data.witness,Code.time_bind]
  cases (d.side W S T zero p j).val with
  | none => exact h.weaken (by omega) (Nat.zero_le _)
  | some a =>
    simp only [Code.time_bind]
    apply (h.add (check_paid d S B a)).weaken
    · unfold checkTime projected; omega
    · exact Nat.zero_le _

end DFVS.Flat.GateWitness
