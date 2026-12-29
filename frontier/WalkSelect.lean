import WalkBranch

/-! # Feeding the terminal selector from the nested subset -/
namespace DFVS.Flat.WalkSelect
open WalkCalls (Node)
open MaskLoad (Setup)
open Induce (Mem)
open Indexed (Code Mask State capM)
open Slots (BankAt Keep width)
open Shade (slot)
open RegionStage (base)
open WalkState (Held Moved)
variable {V : Type} [DecidableEq V] [Fintype V] {q h b i : ℕ} {M N : Mem}
  {key : V → ℕ} {d : Indexed.Data V} {W L : Mask V} {x : State V} (z : Node h b i)

structure Expanded (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W : Mask V) (x : State V) : Prop where
  output : Setup q N key d
  low : Keep M N (14*q) (23*q)
  high : Keep M N (24*q) (42*(q*q))
  result : BankAt N key (z.active d W x) (23*q)
  trace : let A := (d.nested z.t W z.r i).val
    ∃ P H, ThinNest.Computed z.t d W z.r q key M P i ∧
      RegionStage.Stage q key d P H (base q) (SccReset.cost d+Gates.cost .inter d)
        (capM x.2 A) ∧ Moved q H N key d (capM x.2 A) (base q) (23*q)

theorem expand (k : Setup q M key d) (w : BankAt M key W (14*q)) (u : Held q M key x)
    (hh : h ≤ q) (hs : (d.card W).val ≤ h) : ∃ N, Expanded z q M N key d W x := by
  have qq := Nat.le_mul_of_pos_left q k.hq
  have := WalkState.big k.hq
  obtain ⟨P,p⟩ := ThinNest.execute z.t z.r k.hd k.hn k.hv hh k.hm k.hg w hs
    (show i ≤ z.t.L-1 by have := z.hi; omega)
  have active := u.active.frame k.hn.lt (p.frame.keep.sub (by unfold Slots.stride; omega) (by omega))
  have l : ThinNest.bank q i + q ≤ base q := by unfold ThinNest.bank; split <;> omega
  obtain ⟨H,t⟩ := RegionStage.applyGate (c:=base q)
    (Z:=capM x.2 (d.nested z.t W z.r i).val) k.hd k.hn k.hv p.words p.graph .inter
    active p.result (by omega) l le_rfl (by omega) (Gates.diagonal (g:=.inter) k.hd _ _ (by decide))
  obtain ⟨N,n⟩ := WalkState.move (b:=23*q) k.hd k.hn k.hv t.words t.graph t.output
    (.inr (by omega)) (.inl (by omega)) (by omega) (by omega)
  have stable := p.frame.keep.trans t.keep
  refine ⟨N,⟨k.hd,k.hn,k.hv,n.words,n.graph⟩,
    (stable.sub le_rfl (by omega)).trans (n.frame.keep (.inl le_rfl)),
    (stable.sub (by unfold Slots.stride; omega) le_rfl).trans (n.frame.keep (.inr (by omega))),
    ?_,P,H,p,t,n⟩
  rw [Node.active,k.hd.materialize]
  exact n.result

structure Chosen (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W L : Mask V) (x : State V) : Prop where
  output : Setup q N key d
  low : Keep M N (14*q) (22*q)
  high : Keep M N (24*q) (42*(q*q))
  result : BankAt N key (z.selected d W L x) 0
  trace : ∃ P, Expanded z q M P key d W x ∧
    if z.a = 1 then Moved q P N key d (z.active d W x) (23*q) 0
    else GateResident.Computed q P N key d W x.1 L (z.active d W x) h b z.bound z.size z.split.1.val

theorem choose (k : Setup q M key d) (w : BankAt M key W (14*q)) (u : Held q M key x)
    (l : BankAt M key L (22*q)) (hh : h ≤ q) (hb : b ≤ q) (hs : (d.card W).val ≤ h) :
    ∃ N, Chosen z q M N key d W L x := by
  have qq := Nat.le_mul_of_pos_left q k.hq
  obtain ⟨P,p⟩ := expand z k w u hh hs
  have low := p.low.sub (s:=14*q) (t:=22*q) le_rfl (by omega)
  by_cases e : z.a = 1
  · have := WalkState.big k.hq
    obtain ⟨N,t⟩ := WalkState.move (b:=0) k.hd k.hn k.hv p.output.hm p.output.hg p.result
      (.inr (by omega)) (.inr (by omega)) (by omega) (by omega)
    refine ⟨N,⟨k.hd,k.hn,k.hv,t.words,t.graph⟩,low.trans (t.frame.keep (.inr (by omega))),
      p.high.trans (t.frame.keep (.inr (by omega))),?_,P,p,by rw [if_pos e]; exact t⟩
    rw [Node.selected,Node.pick,if_pos e,Code.val_pure]
    exact t.result
  · have hw := w.frame k.hn.lt (p.low.sub le_rfl (by omega))
    have hc := u.deleted.frame k.hn.lt (p.low.sub (by omega) (by omega))
    have hl := l.frame k.hn.lt (p.low.sub (by omega) (by omega))
    obtain ⟨N,t⟩ := GateResident.execute p.output ⟨hw,hc,hl,p.result⟩ hh hb
      z.bound z.size z.split.1.val
    refine ⟨N,t.output,low.trans (t.keep.sub le_rfl (by omega)),
      p.high.trans (t.keep.sub (by unfold Slots.stride; omega) le_rfl),
      ?_,P,p,by rw [if_neg e]; exact t⟩
    rw [Node.selected,Node.pick,if_neg e]
    exact t.result

end DFVS.Flat.WalkSelect
