import DFVS.RamFlowSearch

/-!
# Executable capped integral flow with indexed banks

The program builds a linked table from the supplied wires, then executes
at most p+1 residual searches and at most p unit augmentations. The same
deterministic transition function supplies the output and the time bound.
It uses the operations of RamFlowMachine, with one elementary loop
iteration per transition. No transition searches a set of wires or
evaluates the reachability relation.

The budget-zero execution from an arbitrary input assignment is also
a standalone residual reachability program, in either orientation.
-/
namespace DFVS.RamFlow
open Flow Finset Function
universe u
variable {N E : Type u} [DecidableEq N] [DecidableEq E]
  {g : Network N E} {vs : List N} {es : List E}
  {start f : E → ℕ} {p k : ℕ} {z : State N E}

theorem Within.halt {w : Banks N E} {ok : Bool} {i : ℕ}
    (h : Within g vs es start z (k,.halt ok,w) i) :
    (step g vs es start)^[i] z = (k,.halt ok,w) := by
  obtain ⟨t,ht,he⟩ := h
  rw [← Nat.sub_add_cancel ht,iterate_add_apply,he]
  exact iterate_fixed (show step g vs es start (k,.halt ok,w) = (k,.halt ok,w) from rfl) _

/-- All costs, including initialization and the last decision, fit within
a linear number of elementary transitions per allowed test. -/
theorem deadline_le (n m p : ℕ) (hn : 0 < n) :
    deadline n m p ≤ 10*(p+1)*(n+m) := by
  have hi : n+m+2 ≤ (p+1)*(n+m+2) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine le_trans (Nat.add_le_add_right hi _) ?_
  rw [← mul_add,mul_comm 10,mul_assoc]
  apply Nat.mul_le_mul_left
  omega

variable [Fintype N]

/-- One search from arbitrary input flow, with arbitrary scratch memory.
The decision on whether to send a unit occurs after the entire search. -/
theorem reach_run (g : Network N E) (hv : Enum vs) (he : Enum es)
    (f : E → ℕ) (w : Banks N E) :
    ∃ r b ok, run g vs es f 0 w = (0,.halt ok,⟨r,f,b⟩) ∧ Marks g f b := by
  obtain ⟨r,hr,h₁⟩ := setup_steps g hv he f 0 w
  obtain ⟨b,hb,h₂⟩ := search_steps hv hr f f 0 w.parent
  have h₃ : Within g vs es f (0,.scan [],⟨r,f,b⟩)
      (0,.halt (b g.dst).isNone,⟨r,f,b⟩) 1 := by
    apply Within.tick
    simp only [step]
    cases (b g.dst).isNone <;> exact .refl _
  refine ⟨r,b,(b g.dst).isNone,?_,hb.complete⟩
  exact (((h₁.trans h₂).trans h₃).mono (by unfold deadline; omega)).halt

theorem reach_spec (g : Network N E) (hv : Enum vs) (he : Enum es) (f : E → ℕ) :
    Marks g f (reach g vs es f) := by
  obtain ⟨_,_,_,hr,hb⟩ := reach_run g hv he f blank
  rw [reach,hr]
  exact hb

/-- Reverse marking from the sink uses the same program, including table
construction, with the endpoints of each wire exchanged. -/
theorem reverse_spec (g : Network N E) (hv : Enum vs) (he : Enum es) (f : E → ℕ) (v : N) :
    (reach g.reverse vs es f v).isSome = true ↔ g.Can f v g.dst :=
  (reach_spec g.reverse hv he f v).trans Network.reverse_can

variable [Fintype E]

/-- Both exits retain the last feasible flow and the complete search tree.
In the negative case the next augmentation would exceed the budget. -/
structure Certificate (g : Network N E) (p : ℕ) (ok : Bool) (w : Banks N E) : Prop where
  feasible : ∃ k ≤ p, g.Feasible w.flow k
  marks : Marks g w.flow w.parent
  blocked : ok = true → ¬ g.Can w.flow g.src g.dst
  lower : ok = false → ∀ X, g.Side X → g.cut X ≤ p → False


private theorem execute_steps {r : Rows N E} (hv : Enum vs) (hr : Indexed g r es.length)
    {f : E → ℕ} {k : ℕ} (p : ℕ) (hf : g.Feasible f k) (b : Parent N E) :
    ∃ j ok w, Certificate g (k+p) ok w ∧
      Within g vs es (fun _ => 0) (p,.clear vs,⟨r,f,b⟩) (j,.halt ok,w)
        ((p+1)*(4*vs.length + 2*es.length + 3)) := by
  obtain ⟨c,hc,hs⟩ := search_steps hv hr (fun _ => 0) f p b
  by_cases hd : c g.dst = none
  · have hh : Within g vs es (fun _ => 0) (p,.scan [],⟨r,f,c⟩)
        (p,.halt true,⟨r,f,c⟩) 1 := by
      apply Within.tick
      simp only [step,hd,Option.isNone_none,↓reduceIte]
      exact .refl _
    refine ⟨p,true,⟨r,f,c⟩,⟨⟨k,Nat.le_add_right ..,hf⟩,hc.complete,?_,by simp⟩,
      (hs.trans hh).mono ?_⟩
    · intro _ hp
      have := (hc.complete g.dst).mpr hp
      simp [hd] at this
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos p))
  obtain ⟨A,ha⟩ := hc.trail _ hd
  have hm : (c g.dst).isNone = false := by simpa [Option.isSome_iff_ne_none] using hd
  cases p with
  | zero =>
    obtain ⟨_,_,hp,_,_⟩ := ha.replay vs es (fun _ => 0) r 0 []
    have hh : Within g vs es (fun _ => 0) (0,.scan [],⟨r,f,c⟩)
        (0,.halt false,⟨r,f,c⟩) 1 := by
      apply Within.tick
      simp only [step,hm,Bool.false_eq_true,↓reduceIte]
      exact .refl _
    refine ⟨0,false,⟨r,f,c⟩,⟨⟨k,le_rfl,hf⟩,hc.complete,by simp,?_⟩,
      (hs.trans hh).mono (by omega)⟩
    intro _ X hx hx'
    have h := (hf.augment hp).lower hx
    omega
  | succ p =>
    obtain ⟨L,q,hq,hb,ht⟩ := ha.replay vs es (fun _ => 0) r p []
    have hback : Within g vs es (fun _ => 0) (p+1,.scan [],⟨r,f,c⟩)
        (p,.back g.dst [],⟨r,f,c⟩) 1 := by
      apply Within.tick
      simp only [step,hm,Bool.false_eq_true,↓reduceIte,Nat.succ_ne_zero,Nat.add_sub_cancel]
      exact .refl _
    have hclear : Within g vs es (fun _ => 0) (p,.send [],⟨r,q,c⟩)
        (p,.clear vs,⟨r,q,c⟩) 1 := .tick (.refl _)
    obtain ⟨j,ok,w,hw,hh⟩ := execute_steps hv hr p (hf.augment hq) c
    rw [show k + p.succ = k+1+p by omega]
    refine ⟨j,ok,w,hw,(((((hs.trans hback).trans hb).trans ht).trans hclear).trans hh).mono ?_⟩
    have ha' : A.card ≤ vs.length := hv.length ▸ card_le_univ A
    rw [Nat.succ_mul (p+1)]
    omega
termination_by p

/-- The executed program halts within its deadline even on arbitrary
initial scratch data. The certificate describes precisely this output. -/
theorem run_spec (g : Network N E) (hv : Enum vs) (he : Enum es) (p : ℕ)
    (w : Banks N E) :
    ∃ j ok out, run g vs es (fun _ => 0) p w = (j,.halt ok,out) ∧ Certificate g p ok out := by
  obtain ⟨r,hr,hs⟩ := setup_steps g hv he (fun _ => 0) p w
  obtain ⟨j,ok,out,ho,ht⟩ := execute_steps hv hr p (Network.zero_feasible g) w.parent
  rw [zero_add] at ho
  exact ⟨j,ok,out,(hs.trans ht).halt,ho⟩

theorem solveWith_spec (g : Network N E) (hv : Enum vs) (he : Enum es) (p : ℕ) :
    Correct g p (solve g vs es p) ∧
    ∀ t, solveWith g vs es p = some t → Marks g t.flow t.parent := by
  obtain ⟨j,ok,out,hr,hc⟩ := run_spec g hv he p blank
  unfold solve solveWith
  rw [hr]
  cases ok with
  | false => exact ⟨⟨fun _ => hc.lower rfl,by simp [output]⟩,by simp [output]⟩
  | true =>
    obtain ⟨k,hk,hf⟩ := hc.feasible
    refine ⟨⟨by simp [output],?_⟩,?_⟩
    · intro q hq
      cases hq
      exact ⟨k,hk,hf,hc.blocked rfl⟩
    intro t ht
    cases ht
    exact hc.marks

theorem solve_spec (g : Network N E) (hv : Enum vs) (he : Enum es) (p : ℕ) :
    Correct g p (solve g vs es p) :=
  (solveWith_spec g hv he p).1

end DFVS.RamFlow
