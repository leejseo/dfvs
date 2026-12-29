import GateLoop
import DFVS.RamColor

/-! # Selecting by cardinality with a fixed subset counter -/
namespace DFVS.Flat.ThinCounter
open Cslib.WordRAM
open GateMachine (Bank Config Ready Holds Retains atPC)
open Indexed (Code Mask cup single)
open private award from GateVisit
open private extend from GateMachine
open private turn_on turn_off list_kept from GateLoop

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {X : Mask V} {r : ℕ × Mask V}
  {a : Config} {w j : ℕ} {b : Bank} {L : List V}

/-- The cardinality test is sufficient. At the witness site go directly
to the rank comparison. -/
def program : Program .standard 17 := GateMachine.program ++ [.jump 13]

theorem fixed : program.length = 42 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with l|r
    · exact GateMachine.fixed.2.1 _ l
    · obtain rfl := List.mem_singleton.mp r; trivial
  · rintro ⟨i,hi,h⟩
    rcases List.mem_append.mp hi with l|r
    · exact GateMachine.fixed.2.2 ⟨i,l,h⟩
    · obtain rfl := List.mem_singleton.mp r; exact h

def choose (d : Indexed.Data V) (s : ℕ) (r : ℕ × Mask V) (X : Mask V) : Code (ℕ × Mask V) := do
  let ok ← d.hasSize s X
  return if ok then Indexed.Data.chooseStep r X else r

theorem visit (g : Ready a w key d) (h : Holds a w key d X r b) (hp : a.p = a.s) :
    let f := choose d a.s r X
    ∃ z t, Runs w program (atPC a 0 b) (atPC a 28 z) t ∧ Holds a w key d X f.val z ∧
      Retains a b z ∧ z.i = a.e ∧ t+18 ≤ 30*f.time := by
  simp only [choose,Code.val_bind,Code.time_bind,Code.val_pure,Code.time_pure,
    Indexed.Data.hasSize,Indexed.Data.time_card,decide_eq_true_eq]
  by_cases he : (d.card X).val = a.s
  · rw [if_pos he]
    have small : a.p ≤ d.vs.length := by
      rw [hp,← he,Indexed.Data.val_card]; exact List.length_filter_le _ _
    let u := {b with u := 0, v := 4^a.p}
    let v := {u with v := u.v-1}
    have hs : GateMachine.Run w a 0 b 9 u (5*a.p+4) := GateMachine.beginCount g.power
      (h.card.trans he)
    have ht : GateMachine.Run w a 9 u 41 v 3 := GateMachine.nextTicket
      (Nat.pow_pos (by decide)).ne' g.power
    have hj : Next w program (atPC a 41 v) (atPC a 13 v) := step_jump (t := 13) rfl
    have hv : Holds a w key d X r v := h.frame rfl rfl rfl
    obtain ⟨z,t,p,out,e,k⟩ := award g hv
    have left := (extend (Q := [.jump 13]) (hs.trans ht)).trans (.single hj)
    exact ⟨_,_,left.trans (extend (p.trans (GateMachine.reset z))),out.frame rfl rfl rfl,e,rfl,
      by omega⟩
  · rw [if_neg he]
    have c : b.c ≠ a.s := fun e => he (h.card.symm.trans e)
    exact ⟨_,_,extend ((GateMachine.mismatch c).trans (GateMachine.reset b)),h.frame rfl rfl rfl,
      Retains.refl _ _,rfl,by omega⟩

variable [DecidableEq V] [Fintype V]

/-- Start a suffix at PC 0 with its bits off. At exit the suffix
has returned to zero and the cursor points just before its start. -/
theorem loop (g : Ready a w key d) (h : Holds a w key d X r b)
    (lo : 12*a.q ≤ j) (hi : j+L.length = a.e)
    (keys : Block.HoldsList j (L.map key) b.mem)
    (nd : L.Nodup) (hz : ∀ v ∈ L, X v = false) (hp : a.p = a.s) :
    let f := d.enumSub (choose d a.s) L X r
    ∃ z t, Runs w program (atPC a 0 b) (atPC a 28 z) t ∧ Holds a w key d X f.val z ∧
      Retains a b z ∧ z.i = j ∧ t+18 ≤ 30*f.time := by
  induction L generalizing X r b j with
  | nil =>
    have eq : j = a.e := hi
    subst j
    exact visit g h hp
  | cons v L ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨head,tail⟩ := Block.holdsList_cons_iff.mp keys
    obtain ⟨off,zeros⟩ := List.forall_mem_cons.mp hz
    rw [List.length_cons] at hi
    have len : j+1+L.length = a.e := by omega
    have lo' : 12*a.q ≤ j+1 := by omega
    obtain ⟨U,t₁,first,r₁,f₁,c₁,l₁⟩ := ih h lo' len tail nd zeros
    have pj : U.mem j = key v :=
      (Block.holdsList_cons_iff.mp (list_kept (L := v::L) g lo hi keys f₁)).1
    obtain ⟨Y,up,on,f₂⟩ := turn_on g r₁ lo (by omega) pj c₁ off
    have kept := list_kept g lo' len tail (f₁.trans f₂)
    have rest : ∀ u ∈ L, cup (single v) X u = false := by
      intro u hu
      have ne : u ≠ v := by rintro rfl; contradiction
      simp [single,cup,ne,zeros u hu]
    obtain ⟨Z,t₂,last,r₂,f₃,c₂,l₂⟩ := ih on lo' len kept nd rest
    have frame := (f₁.trans f₂).trans f₃
    have qj : Z.mem j = key v :=
      (Block.holdsList_cons_iff.mp (list_kept (L := v::L) g lo hi keys frame)).1
    obtain ⟨N,down,hold,f₄,c₄⟩ := turn_off g r₂ lo (by omega) qj c₂ off
    simp only [Indexed.Data.enumSub,Code.val_bind,Code.time_bind,g.hd.materialize]
    exact ⟨_,_,((first.trans (extend up)).trans last).trans (extend down),hold,
      frame.trans f₄,c₄,by omega⟩

end DFVS.Flat.ThinCounter
