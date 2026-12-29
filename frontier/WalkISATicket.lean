import TicketWitness

/-! # A complete sequence of graph calls per ticket -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Slots (Words BankAt GraphAt width)
open Induce (Mem)
open Indexed (Mask Code)
open TicketSearch (Attempt Ready fee)
open WalkCalls (ticket total)

variable {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {q b h : ℕ}
  {d : Indexed.Data V} {W : Mask V} {M N : Mem}

theorem attempt (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hb : b ≤ q)
    (hh : h ≤ q) (hs : (d.card W).val = h) (hm : Ready q key d W M) (r : Branch h b) {L : List Job} (planned : Proposed d W r L) :
    ∃ N, Attempt q key d W r M N ∧ cert q key d W r M N := by
  obtain ⟨N,test⟩ := physicalAttempt hd hn hv hb hh hs hm r planned
  exact ⟨N,test,test.certified⟩

theorem supplies (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hb : b ≤ q)
    (hh : h ≤ q) (hs : (d.card W).val = h) :
    TicketPatch.Supplies q key d W (cert (h:=h) (b:=b) q key d W) := by
  intro r M hm
  obtain ⟨A,F⟩ := planned_route hd hs r
  exact attempt hd hn hv hb hh hs hm r F

end DFVS.Flat.WalkISA
