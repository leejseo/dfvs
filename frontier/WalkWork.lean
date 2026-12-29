import WalkISACall
import TicketFinish

/-! # Interface between the profile traversal and the proposal check -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM Link
open TicketPatch (R localWidth)
open Induce (Mem)
open Indexed (Mask)

def Sweep (G : Segment R) (q K c : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V} {W : Mask V}
    {h b : ℕ} {p : Profile h b} {u : p.Ticket} {x : RamTicket.Outer h b}
    {y : Data R} {T M N D : Mem} {A : List Job} {t : ℕ},
    Frame q K h b T M D d y →
    TicketPatch.Loaded (localWidth q K+2) y x p u →
    y.regs 64 = 0 →
    y.regs 166 = TicketPatch.base q K →
    y.regs 166 ≤ y.regs 67 →
    y.Bounded (localWidth q K+2) →
    Proposed d W (⟨p,u⟩ : Branch h b) A →
    Steps q h b d M N (schedule A) t →
    ∃ z n, G.RunsTo (localWidth q K+2) y z n ∧
      n ≤ c*(t+TicketSearch.fee d W none (⟨p,u⟩ : Branch h b)+1) ∧ Frame q K h b T N D d z ∧
      ∀ i : Fin R, i.val < 168 → z.regs i = y.regs i

end DFVS.Flat.WalkISA
