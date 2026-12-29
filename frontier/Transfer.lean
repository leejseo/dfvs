import Slots
import Copy
import Scatter

/-! # Archiving and retrieving the three masks and the graph records -/
namespace DFVS.Flat.Slots
open Cslib.WordRAM Induce
variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {p : Indexed.Division V}
  {q w i j s t : ℕ} {M N P : Mem} {xs ys : List ℕ}

/-- A sequence of calls of the two fixed transfer programs, including
each final halt. Calls share a memory. Their arguments are supplied in
registers at entry. -/
inductive Moves (w : ℕ) : Mem → Mem → ℕ → Prop where
  | nil (M : Mem) : Moves w M M 0
  | block {M N : Mem} {i j : ℕ} {xs : List ℕ} (h : Copy.Copied w M N i j xs) :
      Moves w M N (6*xs.length+2)
  | bank {V : Type} {M N : Mem} {key : V → ℕ} {d : Indexed.Data V} {q i s t : ℕ} {x : Indexed.Mask V}
      (h : Scatter.Copied w M N key d x q i s t) :
      Moves w M N (9*d.vs.length+2)
  | seq {M N P : Mem} {a b : ℕ} (x : Moves w M N a) (y : Moves w N P b) :
      Moves w M P (a+b)

theorem Moves.fits (h : Moves w M N i) (ho : Fits w 1) (hm : Words w M) :
    Words w N := by
  induction h with
  | nil => exact hm
  | block h => exact h.fits hm ho
  | bank h => exact h.fits hm ho
  | seq _ _ ih jh => exact jh (ih hm)

/-- A transfer only touches the live mask banks and records of its target. -/
structure Shift (w q i : ℕ) (M N : Mem) (c : ℕ) : Prop where
  run : Moves w M N c
  frame : WritesIn M N i (i+stride q)
  middle : Keep M N (i+3*q) (i+8*q)

def price (d : Indexed.Data V) (n : ℕ) := 27*d.vs.length+6*n+8

private theorem send (hd : d.Valid) (hn : Keys.Names key q)
    (ha : GraphAt M key d (i+8*q)) (hv : d.vol ≤ q)
    {x : Indexed.Mask V} (h : BankAt M key x (i+s))
    (hs : s ≤ 2*q) (sep : i+stride q ≤ j ∨ j+stride q ≤ i)
    (hi : Fits w (i+stride q)) (hj : Fits w (j+stride q)) :
    ∃ N, Scatter.Copied w M N key d x q (i+8*q) (i+s) (j+s) := by
  unfold stride at *
  unfold Indexed.Data.vol at hv
  exact Scatter.copy hd hn.lt hn.inj (by omega) (by omega)
    (hi.of_le (by omega)) (hi.of_le (by omega)) (hj.of_le (by omega)) ha.diagonal h

theorem Snapshot.transfer (h : Snapshot q i M key d p xs)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hl : (pack key d ++ xs).length ≤ 6*q) (sep : i+stride q ≤ j ∨ j+stride q ≤ i)
    (hi : Fits w (i+stride q)) (hj : Fits w (j+stride q)) :
    ∃ N, Shift w q j M N (price d (pack key d ++ xs).length) ∧ Snapshot q j N key d p xs := by
  have h0 : BankAt M key p.A (i+0) := h.a
  obtain ⟨U,hu⟩ := send hd hn h.graph hv h0 (by omega) sep hi hj
  have wu : WritesIn M U j (j+q) := hu.frame
  have hU := h.frame hn.lt hl (wu.keep (by unfold stride at *; omega))
  obtain ⟨T,ht⟩ := send hd hn hU.graph hv hU.b (by omega) sep hi hj
  have wt : WritesIn U T (j+q) (j+q+q) := ht.frame
  have hT := hU.frame hn.lt hl (wt.keep (by unfold stride at *; omega))
  obtain ⟨S,hs⟩ := send hd hn hT.graph hv hT.sep le_rfl sep hi hj
  have ws : WritesIn T S (j+2*q) (j+2*q+q) := hs.frame
  have hS := hT.frame hn.lt hl (ws.keep (by unfold stride at *; omega))
  obtain ⟨N,hN⟩ := Copy.copy (j := j+8*q) hS.records (by unfold stride at sep; omega)
    (hi.of_le (by unfold stride; omega)) (hj.of_le (by unfold stride; omega))
  have wn : WritesIn S N (j+8*q) (j+8*q+(pack key d ++ xs).length) := hN.written.away
  have h₁ : BankAt U key p.A j := hu.written
  have h₂ : BankAt T key p.B (j+q) := ht.written
  have h₃ : BankAt S key p.S (j+2*q) := hs.written
  refine ⟨N,⟨?_,?_,?_⟩,⟨h₁.frame hn.lt ?_,h₂.frame hn.lt ?_,h₃.frame hn.lt ?_,hN.written.held⟩⟩
  · have e := Moves.seq (.bank hu) (.seq (.bank ht) (.seq (.bank hs) (.block hN)))
    convert e using 1
    unfold price
    omega
  · intro z hz
    unfold stride at hz
    exact (wn z (by omega)).trans ((ws z (by omega)).trans
      ((wt z (by omega)).trans (wu z (by omega))))
  · intro z l r
    exact (wn z (by omega)).trans ((ws z (by omega)).trans
      ((wt z (by omega)).trans (wu z (by omega))))
  · intro z l r
    exact (wn z (by omega)).trans ((ws z (by omega)).trans (wt z (by omega)))
  · intro z l r
    exact (wn z (by omega)).trans (ws z (by omega))
  · exact wn.keep (by omega)

end DFVS.Flat.Slots
