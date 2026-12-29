import TicketBack

/-! # Substitution of a graph routine in the restoration code -/
namespace DFVS.Flat.TicketBack
open Cslib.WordRAM Link
open TicketPatch (R Code)
open Induce (Mem)

def Implements (G : Segment R) (q K c : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {H : Indexed.Data V}
      {X : Indexed.Mask V} {h b : ℕ} {T : Mem} {F : TicketPatch.Reg},
    h+b ≤ K → TicketPatch.Worker G (W q K) q K h b key H X T F c TicketPatch.Unrestricted

theorem Journey.runs {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ}
    {G : Segment R} {q K c n : ℕ} {Q : Code} {s z : State R}
    (j : Journey key q K Q (G.seq TicketPatch.clear) s z n)
    (work : Implements G q K c) (hs : s.data.Bounded (W q K)) :
    ∃ m ≤ (c+128)*n, Runs (W q K) Q s z m := by
  induction j with
  | code steps => exact ⟨_,Nat.le_mul_of_pos_left _ (by omega),steps⟩
  | call bound run => exact TicketPatch.Trip.worker run (work bound) hs
  | seq _ _ a b =>
    obtain ⟨m,le,go⟩ := a hs
    obtain ⟨v,lt,next⟩ := b (go.bounded hs)
    rw [Nat.mul_add]
    exact ⟨m+v,Nat.add_le_add le lt,go.trans next⟩

end DFVS.Flat.TicketBack
