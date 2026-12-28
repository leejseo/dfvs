import DFVS.RamCheck
import DFVS.RamRows

/-! # Relating indexed inputs to the graph and branch charges -/
namespace DFVS.RamCycle
open Finset RamCheck

variable {n m : ℕ}

def Input.withMask (g : Input n) (X : Bits n) : Input n :=
  {g with deleted := X}

@[simp] theorem Input.withMask_graph (g : Input n) (X : Bits n) :
    (g.withMask X).graph = g.graph := rfl

@[simp] theorem Input.withMask_arcs (g : Input n) (X : Bits n) :
    (g.withMask X).arcs = g.arcs := rfl

@[simp] theorem Input.withMask_removed (g : Input n) (X : Bits n) :
    (g.withMask X).removed = members X := rfl

/-- Row order is unrestricted. The comparison to arcCount requires at most
one entry per adjacent ordered pair. The DFS itself allows repetitions. -/
def Input.Simple (g : Input n) := ∀ u, Function.Injective (g.adj u)

theorem Input.arcs_eq (g : Input n) (h : g.Simple) :
    g.arcs = Compression.arcCount g.graph := by
  let A := fun u => List.ofFn (g.adj u)
  have r : Scan.Represents A g.graph := by
    refine ⟨?_,fun u => List.nodup_ofFn.mpr (h u)⟩
    funext u v
    exact propext List.mem_ofFn
  simpa [Scan.entries,A,Input.arcs] using r.entries_eq

theorem rows_exist (G : Fin n → Fin n → Prop) :
    ∃ g : Input n, g.graph = G ∧ g.Simple := by
  let A := Scan.lists G
  let g : Input n := ⟨fun u => (A u).length,fun u => (A u).get,fun _ => false⟩
  obtain ⟨he,hs⟩ := Scan.lists_represents G
  refine ⟨g,?_,fun u => List.nodup_iff_injective_get.mp (hs u)⟩
  refine Eq.trans ?_ he
  funext u v
  exact propext List.mem_iff_get.symm

/-- The width includes room for the header, the budget and the local clocks.
The number of tickets and their aggregate charge are not machine registers. -/
def width (n m b : ℕ) := Nat.log2 (16 * (n + m + b + 1)) + 1

theorem fits {b x : ℕ} (h : x ≤ 16 * (n + m + b + 1)) :
    x < 2 ^ width n m b :=
  lt_of_le_of_lt h ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _))

/-- The last cycle charge contains a full scan of the original graph,
even if every arc is suppressed by the deletion set. -/
theorem final_scan (g : Input n) (hs : g.Simple) (X : Finset (Fin n)) :
    n + g.arcs ≤ Cycle.visits g.graph X := by
  unfold Cycle.visits
  rw [g.arcs_eq hs,Fintype.card_fin]
  exact Nat.le_add_left _ _

theorem ticket_scan (g : Input n) (hs : g.Simple) (W : Finset (Fin n)) {b : ℕ}
    (q : Branch W.card b) :
    n + g.arcs ≤ (q.1.executeVisits g.graph W q.2).2 := by
  unfold Profile.executeVisits
  exact (final_scan g hs _).trans (Nat.le_add_left _ _)

end DFVS.RamCycle
