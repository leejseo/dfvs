import Slots

/-! # Two disjoint address ranges for restoration and the ticket program -/
namespace DFVS.Flat.WorkMemory
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words BankAt width)

variable {w q i : ℕ} {V : Type} {d : Indexed.Data V} {key : V → ℕ}
  {M A N : Mem} {X : Indexed.Mask V} {xs : List ℕ}

def pair (w : ℕ) (M A : Mem) : Mem := fun z => if z < 2^w then M z else A (z-2^w)

def upper (w : ℕ) (N : Mem) : Mem := fun i => N (2^w+i)

theorem low (h : Fits w i) : pair w M A i = M i := if_pos h

theorem high (w : ℕ) (M A : Mem) (i : ℕ) : pair w M A (2^w+i) = A i := by
  simp [pair]

theorem split (h : ∀ z, Fits w z → N z = M z) : N = pair w M (upper w N) := by
  funext z
  by_cases e : z < 2^w
  · exact (h z e).trans (low e).symm
  rw [pair,if_neg e,upper,Nat.add_sub_cancel' (by omega)]

theorem words (hm : Words w M) (ha : Words w A) : Words w (pair w M A) := by
  intro z
  unfold pair
  split
  · exact hm _
  · exact ha _

theorem widen (hm : Words w M) : Words (w+1) M := fun z => (hm z).mono (by omega)

theorem fits (h : Fits w i) : Fits (w+1) (2^w+i) := by
  unfold Fits at *
  rw [pow_succ]
  omega

theorem records (h : Block.HoldsList i xs M) (hi : Fits w (i+xs.length)) :
    Block.HoldsList i xs (pair w M A) :=
  h.frame (fun _ _ r => low (hi.of_le (by omega)))

theorem shifted (h : Block.HoldsList (2^w+i) xs M) : Block.HoldsList i xs (upper w M) := by
  intro k
  change M (2^w+(i+k.val)) = xs[k.val]
  rw [← Nat.add_assoc]
  exact h.get _ k.isLt

theorem bank (hn : Keys.Names key q) (hx : BankAt M key X i) (hi : Fits w (i+q)) :
    BankAt (pair w M A) key X i := by
  intro v
  have := hn.lt v
  exact (low (hi.of_le (by omega))).trans (hx v)

theorem answer (hx : BankAt A key X 0) : BankAt (pair w M A) key X (2^w) := by
  intro v
  rw [add_comm,high]
  simpa using hx v

theorem replace (hd : Fits w (i+q)) :
    Slots.put (pair w M A) i q key d X = pair w (Slots.put M i q key d X) A := by
  funext z
  simp only [Slots.put,pair]
  unfold Fits at hd
  split <;> split <;> first | rfl | omega

end DFVS.Flat.WorkMemory
