import Slots
import DFVS.RamGraphSearch

/-! # Adjacency lists in word memory -/
namespace DFVS.Flat.SccBase
open Induce (Mem)
variable {V : Type}

def Row (M : Mem) (key : V → ℕ) (l h : ℕ) : ℕ → List V → Prop
  | p, [] => p = 0
  | p, x::xs => l ≤ p ∧ p+2 ≤ h ∧ M p = key x ∧ Row M key l h (M (p+1)) xs

variable [DecidableEq V]

def tables (d : Indexed.Data V) : RamScc.Tables V :=
  d.es.foldl (fun t e => RamScc.emit t e.1 e.2) (RamScc.empty V)

def rank (d : Indexed.Data V) :=
  RamScc.rank d.vs (tables d).fwd (tables d).rev d.vs.length d.es.length

end DFVS.Flat.SccBase
