import GateLoop
import Reinsert

/-! # Preparing the physical terminal list and the two subset banks -/
namespace DFVS.Flat.GateMachine
open Cslib.WordRAM
open Induce (Mem)
open Indexed (Mask Code zero)
open Slots (BankAt Words GraphAt width WritesIn Keep stride)
open Pivot (base)

variable {V : Type} {q p s j : ℕ} {key : V → ℕ} {d : Indexed.Data V}
  {M N P : Mem} {W S T : Mask V}

structure Preserved (q : ℕ) (M N : Mem) : Prop where
  saved : Keep M N (10*q) (12*q)
  keep : Keep M N (stride q) (42*(q*q))

theorem Preserved.trans (h : Preserved q M N) (g : Preserved q N P) : Preserved q M P :=
  ⟨h.saved.trans g.saved,h.keep.trans g.keep⟩

theorem Preserved.high (hq : 0 < q) (h : Keep M N (8*q) (base q)) : Preserved q M N :=
  ⟨h.sub (by omega) (by have := Pivot.low hq; omega),
    h.sub (by unfold stride; omega) (by unfold base; omega)⟩

theorem Preserved.arcs (h : Preserved q M N) (hv : d.vol ≤ q)
    (hs : CutStage.Saved q M key d) : CutStage.Saved q N key d := by
  apply Block.HoldsList.frame hs
  intro i l u
  rw [Induce.arcs,Induce.length_words] at u
  unfold Indexed.Data.vol at hv
  exact h.saved i l (by unfold CutStage.save at u; omega)

def startCost (d : Indexed.Data V) (T : Mask V) :=
  Publish.cost d + 3*d.vs.length + Reinsert.listTime d T + SccReset.cost d + 2*(9*d.vs.length+2)

theorem start_le (d : Indexed.Data V) (T : Mask V) :
    startCost d T ≤ 44*d.vs.length+11 := by
  rw [startCost,Reinsert.listTime,Indexed.Data.val_list,Publish.cost,SccReset.cost]
  have := List.length_filter_le T d.vs
  omega

structure Prepared (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (T : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  frame : Preserved q M N
  keys : Block.HoldsList (12*q) ((d.vs.filter T).map key) N
  candidate : BankAt N key zero (6*q)
  answer : BankAt N key zero (7*q)
  trace : ∃ A B H L, Publish.Written q M A key d T 0 ∧
    Reinsert.Extracted (width q) A B key d T (8*q) 0 (12*q) ∧
    SccReset.Cleared (width q) q (base q) B H key d ∧
    Scatter.Copied (width q) H L key d zero q (8*q) (base q+6*q) (6*q) ∧
    Scatter.Copied (width q) L N key d zero q (8*q) (base q+6*q) (7*q)

theorem prepare (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (T : Mask V) :
    ∃ N, Prepared q M N key d T := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have small := hv
  unfold Indexed.Data.vol at small
  have low := Pivot.low hq
  have hw : Fits (width q) (base q+7*q) := (NetMasks.room hq).of_le (by unfold base; omega)
  have one := hw.of_le (show 1 ≤ base q+7*q by omega)
  have hi := hw.of_le (show 8*q+2*d.vs.length ≤ base q+7*q by omega)
  have hw' := hw.of_le (show 12*q+d.vs.length ≤ base q+7*q by omega)
  have a := Publish.execute (g := 0) hm hd hn hv hg.diagonal (by omega) T
  let A := Slots.put M 0 q key d T
  have ga : GraphAt A key d (8*q) :=
    Block.HoldsList.frame hg (fun _ l _ => a.frame _ (.inr (by omega)))
  have marks : Induce.Marks A key T 0 (8*q) := ⟨fun v => by have := hn.lt v; omega,a.result⟩
  obtain ⟨B,b⟩ := Reinsert.extract marks ga.diagonal (by omega) hw'
  have wb := b.fits a.words one (fits_zero _) (by omega) hw'
  have len := Slots.length_le key d
  have gb : GraphAt B key d (8*q) := Block.HoldsList.frame ga
    (fun _ _ u => b.written.away _ (.inl (by omega)))
  obtain ⟨H,f⟩ := SccReset.execute hd hn hv wb hw low gb
  have gh : GraphAt H key d (8*q) := Block.HoldsList.frame gb
    (fun _ _ u => f.frame _ (.inl (by omega)))
  have no : BankAt H key zero (base q+6*q) := by
    intro v; rw [Nat.add_comm]; exact f.zero v
  obtain ⟨L,l⟩ := Scatter.copy (t := 6*q) hd hn.lt hn.inj (.inr (by omega)) (.inr (by omega))
    hi (hw.of_le (by omega)) (hw.of_le (by omega)) gh.diagonal no
  have gl : GraphAt L key d (8*q) := Block.HoldsList.frame gh
    (fun _ z _ => l.frame _ (.inr (by omega)))
  have nl : BankAt L key zero (base q+6*q) :=
    fun v => (l.frame _ (.inr (by omega))).trans (no v)
  obtain ⟨N,n⟩ := Scatter.copy (t := 7*q) hd hn.lt hn.inj (.inr (by omega)) (.inr (by omega))
    hi (hw.of_le (by omega)) (hw.of_le (by omega)) gl.diagonal nl
  have post : Keep B N (8*q) (base q) := by
    intro i lo hi
    exact (n.frame _ (.inr (by omega))).trans
      ((l.frame _ (.inr (by omega))).trans (f.frame _ (.inl (by omega))))
  have bound : (Reinsert.keys key d T).length ≤ q := by
    rw [Reinsert.keys,List.length_map,Indexed.Data.val_list]
    have := List.length_filter_le T d.vs; omega
  have pre : Preserved q M B := by
    constructor
    · intro i lo hi
      exact (b.written.away i (.inl hi)).trans (a.frame _ (.inr (by omega)))
    · intro i lo hi
      unfold stride at lo
      exact (b.written.away i (.inr (by omega))).trans (a.frame _ (.inr (by omega)))
  refine ⟨N,n.fits (l.fits f.words one) one,Block.HoldsList.frame gl
    (fun _ z _ => n.frame _ (.inr (by omega))),pre.trans (.high hq post),?_,?_,n.written,
    A,B,H,L,a,b,f,l,n⟩
  · have x := b.written.held.frame (mem' := N) (fun _ l h => post _ (by omega) (by omega))
    rwa [Reinsert.keys,Indexed.Data.val_list] at x
  · intro v
    have := hn.lt v
    exact (n.frame _ (.inl (by omega))).trans (l.written v)

end DFVS.Flat.GateMachine
