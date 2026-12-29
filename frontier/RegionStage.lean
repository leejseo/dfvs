import Publish
import Gates
import Pivot

/-! # Sequential allocation for the masks of a split round -/
namespace DFVS.Flat.RegionStage
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words GraphAt Keep width stride BankAt WritesIn)
open Indexed (Mask)
open Gates (Gate)
variable {V : Type} [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ}
  {M N : Mem} {q i a b c t : ℕ} {X Y Z : Mask V}

def base (q : ℕ) := Pivot.base q

inductive Trace (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) : Mem → Mem → ℕ → Prop where
  | send {M N : Mem} {X : Mask V} {g : ℕ} (r : Publish.Written q M N key d X g) :
      Trace q key d M N (Publish.cost d)
  | gate {M N T : Mem} {X Y : Mask V} {g : Gate} {a b j : ℕ}
      (reset : SccReset.Cleared (width q) q j M T key d)
      (run : Gates.Applied (width q) q T N key d g a b (j+6*q) X Y) :
      Trace q key d M N (SccReset.cost d+Gates.cost g d)
  | seq {M T N : Mem} {s t : ℕ} (l : Trace q key d M T s) (r : Trace q key d T N t) :
      Trace q key d M N (s+t)

structure Stage (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (M N : Mem) (c t : ℕ)
    (Z : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  trace : Trace q key d M N t
  output : BankAt N key Z c
  frame : WritesIn M N c (c+q)

omit [DecidableEq V] in
theorem lower (hq : 0 < q) : 20*q ≤ base q := by
  have := Nat.le_mul_of_pos_left q hq
  unfold base Pivot.base
  omega

theorem Stage.carry (h : Stage q key d M N c t Z) (hn : Keys.Names key q)
    (hd : BankAt M key X i) (hi : i+q ≤ c) : BankAt N key X i :=
  hd.frame hn.lt (h.frame.keep (.inl hi))

theorem send (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hm : Words (width q) M)
    (hg : GraphAt M key d (8*q)) (X : Mask V) (hi : i+q ≤ 8*q) :
    ∃ N, Stage q key d M N i (Publish.cost d) X := by
  have r := Publish.execute hm hd hn hv hg.diagonal hi X
  exact ⟨_,r.words,Block.HoldsList.frame hg (fun _ l _ => r.frame _ (.inr (by omega))),
    r.frame.keep (.inr (by unfold stride; omega)),.send r,r.result,r.frame⟩

theorem applyGate (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (g : Gate)
    (hx : BankAt M key X a) (hy : BankAt M key Y b)
    (ha : a+q ≤ c) (hb : b+q ≤ c) (lo : base q ≤ c) (hi : c+q ≤ base q+13*q)
    (val : Gates.value g d X Y = Z) :
    ∃ N, Stage q key d M N c (SccReset.cost d+Gates.cost g d) Z := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have big := lower hq
  let j := c-6*q
  have hj : j+6*q = c := by unfold j; omega
  have fit : Fits (width q) (j+7*q) := (Pivot.room hq).of_le (by unfold base at hi; omega)
  obtain ⟨T,r⟩ := SccReset.execute hd hn hv hm fit (by omega) hg
  have fr : WritesIn M T c (c+q) := r.frame.widen (by omega) (by omega)
  have ht : GraphAt T key d (8*q) := Block.HoldsList.frame hg (fun _ _ h => fr _ (.inl (by
    have := Slots.length_le key d; omega)))
  have hz : BankAt T key Indexed.zero (j+6*q) := by
    intro v
    rw [Nat.add_comm]
    exact r.zero v
  obtain ⟨N,go⟩ := Gates.execute g hn hv r.words ht (fit.of_le (by omega)) (by omega)
    (by omega) (by omega) (hx.frame hn.lt (fr.keep (.inl ha)))
    (hy.frame hn.lt (fr.keep (.inl hb))) hz
  have f : WritesIn M N c (c+q) := fr.trans (go.frame.widen (by omega) (by omega))
  refine ⟨N,go.words,Block.HoldsList.frame hg (fun _ _ h => f _ (.inl ?_)),
    f.keep (.inl ?_),.gate r go,?_,f⟩
  · have := Slots.length_le key d; omega
  · unfold base Pivot.base at lo; omega
  · rw [← hj,← val]; exact go.output

end DFVS.Flat.RegionStage
