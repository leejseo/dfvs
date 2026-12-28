import DFVS.RamSubsets

/-! Interface to the indexed disjoint feedback vertex set subroutine. -/
namespace DFVS.Indexed
variable {V : Type}

/-- A disjoint solver is called only on valid data with a nonempty known
feedback vertex set. Its cost refers to its actual indexed program. -/
def DataDisjoint [Fintype V] (c : ℕ)
    (f : Data V → Mask V → ℕ → Code (Option (Mask V))) : Prop :=
  ∀ (d : Data V), d.Valid → ∀ (W : Mask V), FVS d.rel (read W) → (read W).Nonempty →
    ∀ b : ℕ, (∀ X, (f d W b).val = some X →
      (read X).card ≤ b ∧ Disjoint (read X) (read W) ∧ FVS d.rel (read X)) ∧
    ((f d W b).val = none → ∀ X : Finset V, X.card ≤ b →
      Disjoint X (read W) → ¬ FVS d.rel X) ∧
    (f d W b).time ≤ 2^(b*logStar (read W).card + c*((read W).card+b+1)) * d.vol

end DFVS.Indexed
