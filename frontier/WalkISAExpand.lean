import WalkISANest

/-! # Feeding the terminal selector from the nested subset -/
namespace DFVS.Flat.WalkISA
open WalkSelect (Expanded Chosen)
open LinkGate (low high Addr)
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

def intersection (i : ℕ) : Job := if i = 0 then {kind:=.plain} else {kind:=.nested}

def blendTime (d : Indexed.Data V) := gateTime d .inter + transfer d + 1

omit [Fintype V] in
theorem intersect {P : Mem} (k : Setup q M key d)
    (t : Applied q key d M P .inter (21*q) (ThinNest.bank q i) (base q) W L (capM W L))
    (n : Moved q P N key d (capM W L) (base q) (23*q)) :
    Acts q h b d M N (intersection i) (blendTime d) := by
  have big := WalkState.big k.hq
  unfold base at *
  have f := WalkISA.move k.hv t.words (key:=key) (X:=capM W L) (N:=N)
    (high 0) (low 23) (by simp [high,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega)
    (by simpa [low,high,Addr.atQ] using n)
  by_cases e : i = 0
  · have e₁ := mask k.hv k.hm (key:=key) (N:=P) (X:=W) (Y:=L) (Z:=capM W L) (g:=.inter)
      (low 21) (low 14) (high 0) (by simp [low,high,Addr.atQ]; omega)
      (by simp [low,high,Addr.atQ]; omega) (by simp [high,Addr.atQ]; omega)
      (by simp [high,Addr.atQ,base]; omega)
      (by simpa [low,high,Addr.atQ,ThinNest.bank,e] using t)
    rw [intersection,if_pos e]
    exact simple (e₁.seq f)
  · have e₁ := mask k.hv k.hm (key:=key) (N:=P) (X:=W) (Y:=L) (Z:=capM W L) (g:=.inter)
      (low 21) (low 7) (high 0) (by simp [low,high,Addr.atQ]; omega)
      (by simp [low,high,Addr.atQ]; omega) (by simp [high,Addr.atQ]; omega)
      (by simp [high,Addr.atQ,base]; omega)
      (by simpa [low,high,Addr.atQ,ThinNest.bank,e] using t)
    rw [intersection,if_neg e]
    exact simple (e₁.seq f)

theorem expand (k : Setup q M key d) (w : BankAt M key W (14*q)) (u : Held q M key x)
    (hh : h ≤ q) (hs : (d.card W).val ≤ h) : ∃ N, Expanded z q M N key d W x ∧
      Batch q h b d M N (chain z.t z.r i ++ [intersection i])
        (200*ThinNest.cost z.t d W z.r i + blendTime d) := by
  have qq := Nat.le_mul_of_pos_left q k.hq
  have := WalkState.big k.hq
  obtain ⟨P,p⟩ := ThinNest.execute z.t z.r k.hd k.hn k.hv hh k.hm k.hg w hs
    (show i ≤ z.t.L-1 by have := z.hi; omega)
  have active := u.active.frame k.hn.lt (p.frame.keep.sub (by unfold Slots.stride; omega) (by omega))
  have l : ThinNest.bank q i + q ≤ base q := by unfold ThinNest.bank; split <;> omega
  obtain ⟨H,t⟩ := WalkISA.apply (c:=base q)
    (Z:=capM x.2 (d.nested z.t W z.r i).val) k.hd k.hn k.hv p.words p.graph .inter
    active p.result (by omega) l le_rfl (by omega) (Gates.diagonal (g:=.inter) k.hd _ _ (by decide))
  obtain ⟨N,n⟩ := WalkState.move (b:=23*q) k.hd k.hn k.hv t.words t.graph t.output
    (.inr (by omega)) (.inl (by omega)) (by omega) (by omega)
  have stable := p.frame.keep.trans t.keep
  refine ⟨N,⟨⟨k.hd,k.hn,k.hv,n.words,n.graph⟩,
    (stable.sub le_rfl (by omega)).trans (n.frame.keep (.inl le_rfl)),
    (stable.sub (by unfold Slots.stride; omega) le_rfl).trans (n.frame.keep (.inr (by omega))),
    ?_,P,H,p,t.toStage,n⟩,
    (shrink k.hv k.hm hs p.trace).1.seq (Batch.step (intersect ⟨k.hd,k.hn,k.hv,p.words,p.graph⟩ t n))⟩
  rw [Node.active,k.hd.materialize]
  exact n.result

end DFVS.Flat.WalkISA
