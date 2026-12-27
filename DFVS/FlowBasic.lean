import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation

/-! Finite directed networks with natural capacities and parallel arcs. -/
namespace DFVS.Flow
open Finset
universe u

structure Network (N E : Type u) where
  src : N
  dst : N
  tail : E → N
  head : E → N
  cap : E → ℕ

variable {N E : Type u}

def Network.cut [Fintype E] [DecidableEq N] (g : Network N E) (A : Finset N) : ℕ :=
  ∑ e : E, if g.tail e ∈ A ∧ g.head e ∉ A then g.cap e else 0

def Network.Side (g : Network N E) (A : Finset N) : Prop :=
  g.src ∈ A ∧ g.dst ∉ A

end DFVS.Flow
