import Publish

/-!
# Storing the six network masks in the graph memory

The six input streams are in the indexed vertex order and use the
same diagonal records. Each scan writes in one bank of length q and
passes its final memory to the next scan.
-/
namespace DFVS.Flat.NetMasks
open Cslib.WordRAM
open Induce (Mem)
open Slots (BankAt Words WritesIn GraphAt width)
open Indexed (Mask)

variable {q g : ℕ} {M N : Mem} {V : Type} {d : Indexed.Data V} {key : V → ℕ}

/-- Room for the network work area above the saved recursive frames. -/
theorem room (hq : 0 < q) : Fits (width q) (43*(q*q)+180*q) := by
  by_cases hs : q < 9
  · have : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have h : q < 2^(q.log2+1) := (Nat.log2_lt hq.ne').mp (Nat.lt_succ_self _)
  have hh := Nat.mul_self_le_mul_self h.le
  have hq' := Nat.mul_le_mul_right q (show 9 ≤ q by omega)
  rw [Fits,width,show 2*q.log2+8 = (q.log2+1)+(q.log2+1)+6 by omega,pow_add,pow_add]
  omega

def cost (d : Indexed.Data V) := 6*Publish.cost d

theorem cost_le (d : Indexed.Data V) : cost d ≤ 36*d.vol := by
  unfold cost Publish.cost Indexed.Data.vol
  omega

structure Built (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W S T U I D : Mask V) : Prop where
  words : Words (width q) N
  frame : WritesIn M N 0 (6*q)
  graph : GraphAt N key d (8*q)
  w : BankAt N key W 0
  s : BankAt N key S q
  t : BankAt N key T (2*q)
  u : BankAt N key U (3*q)
  i : BankAt N key I (4*q)
  dropped : BankAt N key D (5*q)
  trace : ∃ M₁ M₂ M₃ M₄ M₅,
    Publish.Written q M M₁ key d W 0 ∧ Publish.Written q M₁ M₂ key d S q ∧
    Publish.Written q M₂ M₃ key d T (2*q) ∧ Publish.Written q M₃ M₄ key d U (3*q) ∧
    Publish.Written q M₄ M₅ key d I (4*q) ∧ Publish.Written q M₅ N key d D (5*q)

private theorem emit (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (X : Mask V) (h : g+q ≤ 8*q) :
    ∃ N, Publish.Written q M N key d X g ∧ GraphAt N key d (8*q) := by
  have p := Publish.execute hm hd hn hv hg.diagonal h X
  exact ⟨_,p,Block.HoldsList.frame hg fun z l _ => p.frame z (.inr (h.trans l))⟩

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (W S T U I D : Mask V) :
    ∃ N, Built q M N key d W S T U I D := by
  obtain ⟨M₁,P₁,G₁⟩ := emit hd hn hv hm hg W (by omega : 0+q ≤ 8*q)
  obtain ⟨M₂,P₂,G₂⟩ := emit hd hn hv P₁.words G₁ S (by omega : q+q ≤ 8*q)
  obtain ⟨M₃,P₃,G₃⟩ := emit hd hn hv P₂.words G₂ T (by omega : 2*q+q ≤ 8*q)
  obtain ⟨M₄,P₄,G₄⟩ := emit hd hn hv P₃.words G₃ U (by omega : 3*q+q ≤ 8*q)
  obtain ⟨M₅,P₅,G₅⟩ := emit hd hn hv P₄.words G₄ I (by omega : 4*q+q ≤ 8*q)
  obtain ⟨N,P₆,G₆⟩ := emit hd hn hv P₅.words G₅ D (by omega : 5*q+q ≤ 8*q)
  have F₅ : WritesIn M₅ N (5*q) (6*q) := P₆.frame.widen le_rfl (by omega)
  have F₄ : WritesIn M₄ N (4*q) (6*q) :=
    (P₅.frame.widen le_rfl (by omega)).trans (F₅.widen (by omega) le_rfl)
  have F₃ : WritesIn M₃ N (3*q) (6*q) :=
    (P₄.frame.widen le_rfl (by omega)).trans (F₄.widen (by omega) le_rfl)
  have F₂ : WritesIn M₂ N (2*q) (6*q) :=
    (P₃.frame.widen le_rfl (by omega)).trans (F₃.widen (by omega) le_rfl)
  have F₁ : WritesIn M₁ N q (6*q) :=
    (P₂.frame.widen le_rfl (by omega)).trans (F₂.widen (by omega) le_rfl)
  have F₀ : WritesIn M N 0 (6*q) :=
    (P₁.frame.widen le_rfl (by omega)).trans (F₁.widen (by omega) le_rfl)
  exact ⟨N,P₆.words,F₀,G₆,P₁.result.frame hn.lt (F₁.keep (.inl (by omega))),
    P₂.result.frame hn.lt (F₂.keep (.inl (by omega))),
    P₃.result.frame hn.lt (F₃.keep (.inl (by omega))),
    P₄.result.frame hn.lt (F₄.keep (.inl (by omega))),
    P₅.result.frame hn.lt (F₅.keep (.inl (by omega))),
    P₆.result,M₁,M₂,M₃,M₄,M₅,P₁,P₂,P₃,P₄,P₅,P₆⟩

end DFVS.Flat.NetMasks
