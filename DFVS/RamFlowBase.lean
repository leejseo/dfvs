import DFVS.Flow

/-! Interface for the indexed residual flow machine. -/
namespace DFVS.RamFlow
open Flow Finset Function
universe u
variable {N E : Type u}

/-- The lists of addresses supplied with a network have no duplicates or gaps. -/
structure Enum (L : List N) : Prop where
  nodup : L.Nodup
  all : ∀ v, v ∈ L

theorem Enum.length [Fintype N] {L : List N} (h : Enum L) :
    L.length = Fintype.card N := by
  classical
  have he : L.toFinset = univ := by ext v; simp [h.all v]
  rw [← List.toFinset_card_of_nodup h.nodup,he,card_univ]

/-- The certificate does not fix the choice of augmenting paths. -/
def Correct [DecidableEq N] [Fintype E] (g : Network N E) (p : ℕ) (z : Option (E → ℕ)) : Prop :=
  (z = none → ∀ X, g.Side X → g.cut X ≤ p → False) ∧
  (∀ f, z = some f → ∃ k ≤ p, g.Feasible f k ∧ ¬ g.Can f g.src g.dst)

/-- A dart is a direction bit and a wire index. True denotes forward. -/
abbrev Dart (E : Type u) := Bool × E
abbrev Rows (N E : Type u) := N → List (Dart E)

/-- The outer option is the mark. The source alone has a mark with no
predecessor. Every other mark stores the dart by which it was discovered. -/
abbrev Parent (N E : Type u) := N → Option (Option (Dart E))

/-- A successful result retains the last search tree as well as the flow. -/
structure Result (N E : Type u) where
  flow : E → ℕ
  parent : Parent N E

def Marks (g : Network N E) (f : E → ℕ) (b : Parent N E) : Prop :=
  ∀ v, (b v).isSome = true ↔ g.Can f g.src v

end DFVS.RamFlow
