import CutStage
import LinkRun

/-!
# Replacing a bit stream by a mask already in memory

The final memory agrees everywhere, including unused keys. This lets us
reuse the exact computation downstream of the publication site.
-/
namespace DFVS.Flat.MaskLoad
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words GraphAt BankAt width)
open Indexed (Mask diff zero)
open private deterministic from LinkRun
open private scan from Publish
open private tick from Gates

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {M N P : Mem}
    {w q i e a b c : ℕ} {X Y : Mask V}

private theorem unique {x : Data 6} {L : List Bool} {t r : ℕ}
    (h : Publish.Trace w x L N t) (g : Publish.Trace w x L P r) : N = P := by
  induction h generalizing r with
  | done _ _ m =>
    cases g with
    | done _ _ r => exact m.symm.trans r
  | more x _ y _ ih =>
    cases g with
    | more u _ v g =>
      have hu := (deterministic x u)
      cases hu
      have hv := (deterministic y v)
      cases hv
      exact ih g

structure Setup (q : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V) : Prop where
  hd : d.Valid
  hn : Keys.Names key q
  hv : d.vol ≤ q
  hm : Words (width q) M
  hg : GraphAt M key d (8*q)

theorem Setup.hq (h : Setup q M key d) : 0 < q :=
  lt_of_lt_of_le (Nat.succ_pos _) h.hv

theorem Setup.hw (h : Setup q M key d) : Fits (width q) (Pivot.base q+q) :=
  (NetMasks.room h.hq).of_le (by unfold Pivot.base; omega)

theorem Setup.small (h : Setup q M key d) : Fits (width q) (14*q) :=
  h.hw.of_le (by have := Pivot.low h.hq; omega)

theorem Setup.step (h : Setup q M key d) (p : Publish.Written q M N key d X c)
    (hc : c+q ≤ 8*q) : Setup q N key d :=
  ⟨h.hd,h.hn,h.hv,p.words,h.hg.frame (fun _ l _ => p.frame _ (.inr (hc.trans l)))⟩

theorem same (h : Setup q M key d) (p : Publish.Written q M N key d X c)
    (hc : c+q ≤ 8*q) (hx : BankAt P key X c)
    (ha : ∀ z, (∀ v, z ≠ key v+c) → P z = M z) : N = P := by
  have f := h.hv
  have := h.hq
  unfold Indexed.Data.vol at f
  exact unique p.trace (scan h.hn hx (h.small.of_le (by omega)) (h.small.of_le (by omega))
    d.vs hc rfl h.hg.diagonal (fun i neq => ha i (fun v => neq v (h.hd.verts.all v))))

theorem stay (h : Setup q M key d) (p : Publish.Written q M N key d X c)
    (hc : c+q ≤ 8*q) (hx : BankAt M key X c) : N = M :=
  same h p hc hx (fun _ _ => rfl)

theorem move (h : Setup q M key d) (p : Publish.Written q M N key d X c)
    (hc : c+q ≤ 8*q) (hx : BankAt M key X a)
    (sep : a+q ≤ c ∨ c+q ≤ a) (src : a ≤ Pivot.base q) :
    Scatter.Copied (width q) M N key d X q (8*q) a c := by
  have f := h.hv
  unfold Indexed.Data.vol at f
  obtain ⟨P,t⟩ := Scatter.copy h.hd h.hn.lt h.hn.inj sep (.inr hc)
    (h.small.of_le (by omega)) (h.hw.of_le (by omega)) (h.small.of_le (by omega)) h.hg.diagonal hx
  rw [same h p hc t.written t.untouched]
  exact t

end DFVS.Flat.MaskLoad
