import FarSide
import GuessIsolate
import Copy
import Scatter
import RegionStage
import DFVS.RamPool

/-!
# Installing and restoring the isolated graph for a separator path

Keep the diagonals, save the old arcs at 10q and stage the surviving
arcs at 12q. Query memory lies below 6q and above the network base, so
the archive survives every callback, even on a failed search.
-/
namespace DFVS.Flat.CutStage
open Cslib.WordRAM
open Induce (Mem arcs)
open Slots (Keep GraphAt BankAt Words WritesIn width stride)
open Indexed (Mask)
open Pivot (base)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {M N P : Mem}
  {C W S T U I D : Mask V} {q p : ℕ}

def Stable (q : ℕ) (M N : Mem) := Keep M N (10*q) (base q)

theorem Stable.refl (q : ℕ) (M : Mem) : Stable q M M := Keep.refl _ _ _

theorem Stable.trans (a : Stable q M N) (b : Stable q N P) : Stable q M P :=
  Keep.trans a b

theorem Stable.keep (a : Stable q M N) : Keep M N (stride q) (42*(q*q)) :=
  Keep.sub a (by unfold stride; omega) (by unfold base; omega)

theorem far_frame [Fintype V] [DecidableEq V]
    (hn : Keys.Names key q) (h : FarSide.Computed q M N key d W S T U p I D) :
    Stable q M N ∧ BankAt N key D (5*q) := by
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
  refine ⟨(a.frame.keep (.inr (show 6*q ≤ 10*q by omega))).trans
    (hi.sub (by omega) le_rfl),?_⟩
  intro v
  have small := hn.lt v
  have := Nat.le_mul_of_pos_left q (show 0 < q by omega)
  exact (hi _ (by omega) (by unfold base; omega)).trans (a.dropped v)

def start (q : ℕ) (d : Indexed.Data V) := 8*q+2*d.vs.length
def save (q : ℕ) := 10*q
def stage (q : ℕ) := 12*q

def moveCost (d : Indexed.Data V) := 12*d.es.length+2

def cost (d : Indexed.Data V) (C : Mask V) :=
  Publish.cost d + moveCost d + GuessIsolate.cost d + moveCost (d.isolate C).val + moveCost d

theorem paid (d : Indexed.Data V) (C : Mask V) :
    cost d C ≤ 30*(d.isolate C).time + 6*d.vs.length := by
  have := GuessIsolate.size_le d C
  rw [cost,Indexed.Data.time_isolate,Publish.cost,GuessIsolate.cost]
  unfold moveCost
  omega

def Saved (q : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V) :=
  Block.HoldsList (save q) (arcs key d) M

theorem Saved.frame (h : Saved q M key d) (hv : d.vol ≤ q) (hs : Stable q M N) :
    Saved q N key d := by
  have lo := Pivot.low (lt_of_lt_of_le (Nat.succ_pos _) hv : 0 < q)
  unfold Indexed.Data.vol at hv
  apply Block.HoldsList.frame h
  intro i l u
  rw [arcs,Induce.length_words] at u
  exact hs i l (by unfold save at u; omega)

structure Opened (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (C : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key (d.isolate C).val (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  saved : Saved q N key d
  trace : ∃ A B P, Publish.Written q M A key d C 0 ∧
    Copy.Copied (width q) A B (start q d) (save q) (arcs key d) ∧
    GuessIsolate.Built (width q) q (start q d) (stage q) 0 B P key d C ∧
    Copy.Copied (width q) P N (stage q) (start q d) (arcs key (d.isolate C).val)

theorem install (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (C : Mask V) :
    ∃ N, Opened q M N key d C := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw : Fits (width q) (14*q) := (NetMasks.room hq).of_le (by omega)
  have one := hw.of_le (show 1 ≤ 14*q by omega)
  have hf := GuessIsolate.size_le d C
  have he : start q d + (arcs key d).length ≤ save q := by
    rw [arcs,Induce.length_words]
    unfold start save Indexed.Data.vol at *
    omega
  have hs : save q + (arcs key d).length ≤ stage q := by
    rw [arcs,Induce.length_words]
    unfold stage save Indexed.Data.vol at *
    omega
  have ht : stage q + 2*d.es.length ≤ 14*q := by
    unfold Indexed.Data.vol at hv
    unfold stage; omega
  have lh : (arcs key d).length = 2*d.es.length := Induce.length_words _ _
  have lr : (arcs key (d.isolate C).val).length = 2*(d.isolate C).val.es.length :=
    Induce.length_words _ _
  have lo : save q ≤ stage q := by unfold save stage; omega
  have a := Publish.execute hm hd hn hv hg.diagonal (g := 0) (by omega) C
  have g : GraphAt (Slots.put M 0 q key d C) key d (8*q) :=
    Block.HoldsList.frame hg fun z l _ => a.frame z (.inr (by omega))
  obtain ⟨dg,ag⟩ := Block.holdsList_append_iff.mp g
  rw [Induce.length_vertices] at ag
  obtain ⟨B,b⟩ := Copy.copy (i := start q d) ag (.inl he) (hw.of_le (by omega)) (hw.of_le (by omega))
  have mask : BankAt B key C 0 := by
    intro v
    have := hn.lt v
    exact (b.written.away _ (.inl (by unfold save; omega))).trans (a.result v)
  obtain ⟨P,c⟩ := GuessIsolate.execute hn (b.fits a.words one) b.source mask
    (j := stage q) (by omega) (by unfold stage; omega) (by unfold stage; omega) (hw.of_le ht)
  obtain ⟨N,e⟩ := Copy.copy c.records (j := start q d) (.inr (by omega))
    (hw.of_le (by omega)) (hw.of_le (by omega))
  refine ⟨N,e.fits c.words one,?_,?_,?_,_,B,P,a,b,c,e⟩
  · apply Block.holdsList_append_iff.mpr
    have eq : (d.isolate C).val.vs = d.vs := by rw [Indexed.Data.val_isolate]
    rw [Induce.length_vertices,eq]
    refine ⟨?_,e.written.held⟩
    rw [Induce.vertices,eq]
    apply Block.HoldsList.frame dg
    intro z l u
    rw [Induce.length_vertices] at u
    change z < start q d at u
    exact (e.written.away z (.inl u)).trans
      ((c.frame z (.inl (by omega))).trans (b.written.away z (.inl (by omega))))
  · intro z l _
    unfold stride at l
    exact (e.written.away z (.inr (by omega))).trans
      ((c.frame z (.inr (by omega))).trans
        ((b.written.away z (.inr (by omega))).trans (a.frame z (.inr (by omega)))))
  · apply b.written.held.frame
    intro z l u
    exact (e.written.away z (.inr (by omega))).trans (c.frame z (.inl (by omega)))

structure Closed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  front : Keep M N 0 (8*q)
  trace : Copy.Copied (width q) M N (save q) (start q d) (arcs key d)

theorem restore (hv : d.vol ≤ q) (hm : Words (width q) M)
    (dg : Block.HoldsList (8*q) (Induce.vertices key d) M) (hs : Saved q M key d) :
    ∃ N, Closed q M N key d := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw : Fits (width q) (14*q) := (NetMasks.room hq).of_le (by omega)
  have he : start q d + (arcs key d).length ≤ save q := by
    rw [arcs,Induce.length_words]
    unfold start save Indexed.Data.vol at *
    omega
  have hi : save q + (arcs key d).length ≤ 14*q := by
    rw [arcs,Induce.length_words]
    unfold save Indexed.Data.vol at *
    omega
  obtain ⟨N,e⟩ := Copy.copy hs (.inr he) (hw.of_le hi) (hw.of_le (by unfold save at *; omega))
  refine ⟨N,e.fits hm (hw.of_le (by omega)),?_,?_,?_,e⟩
  · apply Block.holdsList_append_iff.mpr
    rw [Induce.length_vertices]
    refine ⟨?_,e.written.held⟩
    apply Block.HoldsList.frame dg
    intro i _ u
    rw [Induce.length_vertices] at u
    exact e.written.away i (.inl u)
  · intro z l _
    unfold stride at l
    exact e.written.away z (.inr (by unfold save at *; omega))
  · intro z _ u
    exact e.written.away z (.inl (by unfold start; omega))

theorem close (hv : d.vol ≤ q) (hm : Words (width q) M)
    (hg : GraphAt M key (d.isolate C).val (8*q)) (hs : Saved q M key d) :
    ∃ N, Closed q M N key d := by
  have dg := hg.diagonal
  rw [Induce.vertices,Indexed.Data.val_isolate] at dg
  exact restore hv hm dg hs

end DFVS.Flat.CutStage
