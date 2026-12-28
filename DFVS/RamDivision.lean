import DFVS.RamData

/-! # Indexed representation of the two children of a recursive step -/
namespace DFVS.Indexed

structure Division (V : Type) where
  S : Mask V
  A : Mask V
  B : Mask V
  budget : ℕ

def Division.plan {V : Type} (r : Division V) (d : Data V) [Fintype V] :
    Recursive.Plan d.graph :=
  ⟨read r.S,read r.A,read r.B,r.budget⟩

end DFVS.Indexed
