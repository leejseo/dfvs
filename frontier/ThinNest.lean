import ThinRun
import DFVS.RamWalk

/-! # Reading a chain of subset indices -/
namespace DFVS.Flat.ThinNest
open RamTicket Finset
open Induce (Mem)
open Indexed (Mask Code)
open Slots (Words GraphAt BankAt width)
open GateMachine (Preserved)

variable {V : Type} [DecidableEq V] [Fintype V] {M N : Mem}
  {key : V → ℕ} {q h b : ℕ} {p : Profile h b}
  (t : Meta p) (d : Indexed.Data V) (W : Mask V) (r : p.Masks)

def bank (q : ℕ) (i : ℕ) := if i = 0 then 14*q else 7*q

def rank (i : ℕ) (hi : i < t.L-1) :=
  (r ⟨i,mem_range.mpr (by rw [← t.levels_eq]; exact hi)⟩).val

def cost : ℕ → ℕ
  | 0 => 1
  | i+1 =>
    if hi : i < t.L-1 then
      let S := (d.nested t W r i).val
      cost i + (t.cnt (i+1)).time + 2 +
        if (d.card S).val ≤ h then
          ThinCounter.cost d S (t.cnt (i+1)).val (rank t r i hi)
        else 1
    else 1

omit [Fintype V] in
theorem cost_le (i : ℕ) :
    cost t d W r i ≤ 30*(d.nested t W r i).time := by
  induction i with
  | zero => rw [cost,Indexed.Data.nested,Code.time_pure]; omega
  | succ i ih =>
    rw [cost,Indexed.Data.nested]
    split
    next hi =>
      simp only [Code.time_bind,Indexed.Data.thin,Indexed.Data.time_card,rank]
      split
      · have := ThinCounter.cost_le d (d.nested t W r i).val (t.cnt (i+1)).val (rank t r i hi)
        unfold rank at this
        omega
      · rw [Code.time_pure]; omega
    · rw [Code.time_pure]; omega

inductive Trace (q : ℕ) (key : V → ℕ) : Mem → Mem → ℕ → Prop where
  | start (M : Mem) : Trace q key M M 0
  | next {M P N : Mem} {i : ℕ} (hi : i < t.L-1) (prev : Trace q key M P i)
      (step : ThinCounter.Computed q P N key d (d.nested t W r i).val
        (bank q i) h (t.cnt (i+1)).val (rank t r i hi)) :
      Trace q key M N (i+1)

structure Computed (q : ℕ) (key : V → ℕ) (M N : Mem) (i : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  frame : Preserved q M N
  result : BankAt N key (d.nested t W r i).val (bank q i)
  small : (d.card (d.nested t W r i).val).val ≤ h
  trace : Trace t d W r q key M N i

variable {d W}
theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hh : h ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (hw : BankAt M key W (14*q)) (hs : (d.card W).val ≤ h) {i : ℕ} (hi : i ≤ t.L-1) :
    ∃ N, Computed t d W r q key M N i := by
  induction i with
  | zero =>
    refine ⟨M,hm,hg,⟨.refl _ _ _,.refl _ _ _⟩,?_,?_,.start M⟩
    · rw [Indexed.Data.nested]; exact hw
    · rw [Indexed.Data.nested]; exact hs
  | succ i ih =>
    obtain ⟨P,g⟩ := ih (by omega)
    have lt : i < t.L-1 := hi
    have bound : (t.cnt (i+1)).val ≤ 2*q := by
      rw [t.cnt_val]; have := mask_size p (i+1); omega
    obtain ⟨N,z⟩ := ThinCounter.execute hd hn hv g.words g.graph g.result
      (by unfold bank; split <;> omega) (by unfold bank; split <;> omega)
      g.small bound (rank t r i lt)
    refine ⟨N,z.words,z.graph,g.frame.trans z.frame,?_,?_,.next lt g.trace z⟩
    · rw [Indexed.Data.nested,dif_pos lt,Code.val_bind,Code.val_bind]
      exact z.result
    · rw [Indexed.Data.nested,dif_pos lt,Code.val_bind,Code.val_bind]
      exact z.small

end DFVS.Flat.ThinNest
