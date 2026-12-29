import NetMasks
import ShadeFeed

/-! # Producing the parent table for all children of a split -/
namespace DFVS.Flat.Shade
open Cslib.WordRAM
open Induce (Mem)
open Slots (BankAt Words GraphAt width WritesIn Keep)
open Indexed (Code Mask)
variable {V : Type} {key : V → ℕ} {q i j s m a : ℕ} {M N : Mem} {d : Indexed.Data V}
  {X : Mask V} {P : ℕ → Mask V}

def slot (q i : ℕ) := 24*q+i*q

def Labels (q i : ℕ) (M : Mem) (key : V → ℕ) (P : ℕ → Mask V) :=
  ∀ j, 1 ≤ j → j ≤ q → ∀ v, decide (M (key v+slot q i) = j) = P j v

theorem Labels.frame (h : Labels q i M key P) (hn : Keys.Names key q)
    (keep : Keep M N (slot q i) (42*(q*q))) (hi : i ≤ q) (hq : 0 < q) :
    Labels q i N key P := by
  intro j l r v
  rw [keep _ (by omega) (by have := hn.lt v; have := range hq hi; unfold slot; omega)]
  exact h j l r v

theorem ready (hm : Words (width q) M) (hq : 0 < q) (hi : i ≤ q)
    (hs : s ≤ q) (ha : a ≤ q) (n b : ℕ) (hn : n ≤ q) (hb : b ≤ 10*q) :
    ((Bank.mk M b 0 0 0 0).data (config q n i s a)).Bounded (width q) := by
  refine ⟨?_,hm⟩
  intro r
  apply (NetMasks.room hq).of_le
  have := range hq hi
  fin_cases r <;> simp [Bank.data,config] <;> omega

variable [DecidableEq V]
structure Colored (q i : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (X : Mask V) (a : ℕ) (f : Fin s → Fin m) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  labels : Labels q i N key (d.color X a s f).val
  low : Keep M N (14*q) (slot q i)
  high : Keep M N (slot q (i+1)) (42*(q*q))
  trace : let c := config q d.vs.length i s a
    ∃ H b t, Feed q (clip q f) M H s ∧
      ((Bank.mk H c.stop 0 0 0 0).data c).Bounded (width q) ∧
      Run (width q) c 0 ⟨H,c.stop,0,0,0,0⟩ 16 b t ∧ b.mem = N ∧
      step (width q) program (atPC c 16 b) = .halt 0 ∧ t+1 ≤ 16*d.vs.length+2

set_option maxHeartbeats 950000 in
theorem color (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (hx : BankAt M key X 0)
    (hi : i ≤ q) (hs : s ≤ q) (ha : 1 ≤ a) (hu : a ≤ q) (f : Fin s → Fin m) :
    ∃ N, Colored q i M N key d X a f := by
  have hq : 0 < q := by omega
  have small : d.vs.length ≤ q := by unfold Indexed.Data.vol at hv; omega
  let c := config q d.vs.length i s a
  have hf (k : Fin s) : clip q f k ≤ q := min_le_left _ _
  obtain ⟨H,wh,fr,scan,tab⟩ := feed hq hm _ hs hf s le_rfl
  have htab : Digits c H (clip q f) := fun k => tab k k.isLt
  have g : GraphAt H key d (8*q) := hg.frame (fun _ l _ => fr _ (.inr (by omega)))
  have atH : ∀ v, H (key v) = (X v).toNat := fun v => (fr _ (.inl (hn.lt v))).trans (hx v)
  have room := range hq hi
  obtain ⟨N,x,y,z,t,ht,go,bound,out⟩ := reverseScan (a:=c) (i:=8*q) (clip q f)
    d.vs hd.verts.nodup hn le_rfl le_rfl (by simp [c,config]; omega) hu
    (by simp [c,config]) ((NetMasks.room hq).of_le (by change 24*q+i*q+q ≤ _; omega))
    htab hf hs g.diagonal atH
  change WritesIn H N (slot q i) (slot q i+q) at bound
  have n : GraphAt N key d (8*q) := g.frame (fun _ _ u =>
    bound _ (.inl (by have := Slots.length_le key d; unfold slot; omega)))
  have endScan : Run (width q) c 0 ⟨N,8*q,(d.vs.filter X).length,x,y,z⟩ 16
      ⟨N,8*q,(d.vs.filter X).length,x,y,z⟩ 1 :=
    yes (.eq 2 7) 16 rfl rfl (.refl _)
  have ok := ready wh hq hi hs hu _ c.stop small (by simp [c,config]; omega)
  refine ⟨N,(go.bounded ok).2,n,?_,(fr.keep (.inr (by omega))).trans (bound.keep (.inl le_rfl)),
    (fr.keep (.inr (by unfold slot; omega))).trans
      (bound.keep (.inr (by unfold slot; rw [Nat.succ_mul i q]; omega))),H,_,_,scan,
    ok,go.trans endScan,rfl,step_halt (i:=0) rfl,by omega⟩
  intro j hj hj' v
  rw [show slot q i = c.base by rfl,out v (hd.verts.all v)]
  simp only [Indexed.Data.color,Code.val_bind,Code.val_pure,Code.val_back,Indexed.Data.val_list]
  exact equal f ha hj hj' _ _ _

end DFVS.Flat.Shade
