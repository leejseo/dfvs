import WalkISAMotion
import WalkISARoute
import WalkISACheck
import TicketFee

/-! # A complete sequence of graph calls per ticket -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Slots (Words BankAt GraphAt width)
open Induce (Mem)
open Indexed (Mask Code)
open TicketSearch (Ready fee)
open WalkCalls (ticket total)

variable {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {q b h : ℕ}
  {d : Indexed.Data V} {W : Mask V} {M N : Mem}

def beginJob : Job := {kind:=.init}
def endJob : Job := {kind:=.done}
def schedule (A : List Job) := [beginJob] ++ A ++ [endJob]

def Proposed (d : Indexed.Data V) (W : Mask V) (r : Branch h b) (A : List Job) :=
  Route d W true (RamTicket.prepare r.1).val.L (fun _ => W) (Indexed.zero,W)
    (ticket d W r).requests (d.run (RamTicket.prepare r.1).val W r.2).val A ∧
    ∃ m, Path r.1 r.2 A m ∧ m ≤ fee d W none r

def cert (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) (r : Branch h b)
    (M N : Mem) :=
  ∃ A P n, Proposed d W r A ∧ Steps q h b d M P (schedule A) n ∧
    CheckSet.Tested q 0 (14*q) b P N key d (d.proposal W r) W ∧
    n + 200*CheckSet.charge d (d.proposal W r) ≤ 200*fee d W none r

omit [Fintype V] [DecidableEq V] in
theorem end_le (d : Indexed.Data V) :
    primeTime d + transfer d + 1 + (transfer d+1) ≤ 200*WalkState.endpoints d := by
  unfold primeTime transfer WalkState.endpoints SccReset.cost LinkProject.copyTime
  omega

end DFVS.Flat.WalkISA
