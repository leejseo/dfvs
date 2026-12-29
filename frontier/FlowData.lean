import NetLayout
import DFVS.RamFlowWords

/-! # Linked darts and indexed flow cells -/
namespace DFVS.Flat.FlowData
open Induce (Mem)
open RamFlow
variable {V E : Type} {g : Flow.Network V E} {key : V → ℕ}
  {addr : E → ℕ} {lo hi p : ℕ} {M N : Mem}

def Cell (M : Mem) (key : V → ℕ) (addr : E → ℕ) (g : Flow.Network V E)
    (lo hi p : ℕ) (d : Dart E) : Prop :=
  lo ≤ p ∧ p+6 ≤ hi ∧ M p = key (target g d) ∧ M (p+2) = addr d.2 ∧
  M (p+3) = g.cap d.2 ∧ M (p+4) = d.1.toNat ∧ M (p+5) = key (origin g d)

def Row (M : Mem) (key : V → ℕ) (addr : E → ℕ) (g : Flow.Network V E)
    (lo hi : ℕ) : ℕ → List (Dart E) → Prop
  | p, [] => p = 0
  | p, d::ds => Cell M key addr g lo hi p d ∧ Row M key addr g lo hi (M (p+1)) ds

def wire [DecidableEq E] (fb : ℕ) (L : List E) (e : E) := fb+L.idxOf e

def rows [DecidableEq V] (g : Flow.Network V E) (L : List E) :=
  L.foldl (loadWire g) (fun _ => [])

end DFVS.Flat.FlowData
