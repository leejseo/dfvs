import BackSetup

/-! # Specification of the restoration segment -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Layout Segment At)
open Relocate (Code)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
open Restoration (base)
variable {V : Type} {d : Indexed.Data V} {q k n m len pc K : ℕ}
    {key : V → ℕ} {x y z : Data R} {M N T A : Mem} {W : Mask V} {L : List V}

/-- Only the disjoint ticket site is suspended in this trace. -/
def Solves (a : Segment R) (site : ℕ) : Prop :=
  a.Good ∧
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V} {W : Mask V}
    {q k K : ℕ} {M N A : Mem} {key : V → ℕ} {s : Data R},
    2*k+1 ≤ K → Budgets.Execution q M N key d W k →
    Input s q k d.vs.length d.es.length K →
    s.mem = pair (width q) M A → Words (width q) A →
    ∃ z B t, Trace key q (a.code 0) site K ⟨0,s⟩ ⟨a.size,z⟩ t ∧
      z.mem = pair (width q) N B ∧ Words (width q) B ∧
      z.regs 47 = (d.restore oracleFree W k).val.isSome.toNat ∧
      t ≤ 64*Budgets.charge d W k

end DFVS.Flat.Back
