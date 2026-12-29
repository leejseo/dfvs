import WalkCalls
import RegionStage
import Scatter

/-! # The two mutable masks of a sweep -/
namespace DFVS.Flat.WalkState
open Cslib.WordRAM (Fits)
open Slots (BankAt Words GraphAt WritesIn Keep width)
open Indexed (Mask State zero diff cup)
open RegionStage (base)
open Induce (Mem)
variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {M N P : Mem} {q a b : ℕ}
  {X W : Mask V} {x : State V}

structure Held (q : ℕ) (M : Mem) (key : V → ℕ) (x : State V) : Prop where
  deleted : BankAt M key x.1 (20*q)
  active : BankAt M key x.2 (21*q)

theorem Held.frame (h : Held q M key x) (hn : Keys.Names key q) (e : Keep M N (20*q) (22*q)) :
    Held q N key x :=
  ⟨h.deleted.frame hn.lt (e.sub le_rfl (by omega)),
   h.active.frame hn.lt (e.sub (by omega) (by omega))⟩

theorem room (hq : 0 < q) : Fits (width q) (28*q) := by
  have h := Slots.room hq (i := 1) (by omega)
  unfold Slots.stride at h
  exact h.of_le (by omega)

theorem big (hq : 0 < q) : 43*q ≤ base q := by
  have := Nat.le_mul_of_pos_left q hq
  unfold base Pivot.base
  omega

structure Moved (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (X : Mask V)
    (a b : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  result : BankAt N key X b
  frame : WritesIn M N b (b+q)
  trace : Scatter.Copied (width q) M N key d X q (8*q) a b

theorem move (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (hx : BankAt M key X a) (sep : a+q ≤ b ∨ b+q ≤ a)
    (out : 10*q ≤ b ∨ b+q ≤ 8*q) (src : a+q ≤ base q+13*q) (dst : b+q ≤ 28*q) :
    ∃ N, Moved q M N key d X a b := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw := room hq
  have nn : 8*q+2*d.vs.length ≤ 10*q := by unfold Indexed.Data.vol at hv; omega
  obtain ⟨N,t⟩ := Scatter.copy hd hn.lt hn.inj sep (by omega)
    (hw.of_le (by omega)) ((Pivot.room hq).of_le src) (hw.of_le dst) hg.diagonal hx
  refine ⟨N,?_,?_,t.written,t.frame,t⟩
  · intro z
    by_cases hit : ∃ v, z = key v+b
    · obtain ⟨v,rfl⟩ := hit
      rw [t.written]
      exact hw.of_le ((Bool.toNat_le _).trans (by omega))
    rw [t.untouched _ (fun _ e => hit ⟨_,e⟩)]
    exact hm _
  · exact hg.frame (fun z l r => t.frame z (by have := Slots.length_le key d; omega))

structure Started (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  saved : BankAt N key W (14*q)
  state : Held q N key (zero,W)
  trace : ∃ P, SccReset.Cleared (width q) q (14*q) M P key d ∧ Moved q P N key d W (14*q) (21*q)

theorem start (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (hw : BankAt M key W (14*q)) :
    ∃ N, Started q M N key d W := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have := big hq
  obtain ⟨P,c⟩ := SccReset.execute (b := 14*q) hd hn hv hm ((room hq).of_le (by omega)) le_rfl hg
  have g := hg.frame (mem' := P) (fun z _ r => c.frame z (.inl (by
    have := Slots.length_le key d; omega)))
  have f := hw.frame hn.lt (c.frame.keep (.inl (by omega)))
  obtain ⟨N,t⟩ := move (b := 21*q) hd hn hv c.words g f (.inl (by omega))
    (.inl (by omega)) (by omega) (by omega)
  have z : BankAt P key zero (20*q) := by
    intro v
    rw [show key v+20*q = 14*q+6*q+key v by omega]
    exact c.zero v
  exact ⟨N,t.words,t.graph,f.frame hn.lt (t.frame.keep (.inl (by omega))),
    ⟨z.frame hn.lt (t.frame.keep (.inl (by omega))), t.result⟩,P,c,t⟩

theorem finish (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (hx : Held q M key x) :
    ∃ N, Moved q M N key d x.1 (20*q) 0 := by
  have := big (q := q) (by unfold Indexed.Data.vol at hv; omega)
  exact move hd hn hv hm hg hx.deleted (.inr (by omega)) (.inr (by omega))
    (by omega) (by omega)

end DFVS.Flat.WalkState
