import DFVS.Cycle

/-! # Indexed adjacency rows with a deletion mask

The machine reads the degree, individual row entries and deletion flags
by index. The graph, deletion set and sum of row lengths describe this
input for the specification. The length sum can be supplied as a header.
-/
namespace DFVS.RamCycle
open Finset

structure Input (n : ℕ) where
  deg : Fin n → ℕ
  adj : (u : Fin n) → Fin (deg u) → Fin n
  deleted : Fin n → Bool

variable {n : ℕ}

def Input.arcs (g : Input n) := ∑ u, g.deg u

def Input.graph (g : Input n) (u v : Fin n) : Prop :=
  ∃ j, g.adj u j = v

instance (g : Input n) : DecidableRel g.graph := fun u v => by
  unfold Input.graph
  infer_instance

def Input.removed (g : Input n) : Finset (Fin n) :=
  univ.filter fun v => g.deleted v

@[simp] theorem Input.survives (g : Input n) (u : Fin n) :
    u ∉ g.removed ↔ g.deleted u = false := by simp [Input.removed]

theorem Input.degree_le (g : Input n) (u : Fin n) : g.deg u ≤ g.arcs := by
  exact single_le_sum (f := g.deg) (fun _ _ => Nat.zero_le _) (mem_univ u)

end DFVS.RamCycle
