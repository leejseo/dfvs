import TicketCore
import Mathlib.Tactic.IntervalCases

/-! # Lifting mixed-counter instruction stretches away from their visits -/
namespace DFVS.Flat.TicketCore
open Cslib.WordRAM Relocate
open Induce (Mem)

variable {w t i b h : ℕ} {s z : State 7}

def rank (p : ℕ) := if p = 0 then 0 else if p ≤ 7 then 8-p else 8

set_option maxHeartbeats 600000 in
theorem next_rank (go : Next w Mixed.program s z) : rank s.pc ≤ rank z.pc + 1 := by
  unfold Next step at go
  have hp : s.pc < 13 := by
    by_contra! h
    rw [List.getElem?_eq_none (by rw [Mixed.fixed.1]; exact h)] at go
    contradiction
  generalize s.pc = p at go hp ⊢
  interval_cases p <;> simp only [Mixed.program,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Outcome.next.injEq] at go
  all_goals
    first
    | subst z; simp [rank] <;> split <;> decide
    | split at go
      · simp only [Outcome.next.injEq] at go
        subst z
        simp [rank]
      · contradiction
    | contradiction

theorem elapsed (go : Runs w Mixed.program s z t) :
    rank s.pc ≤ rank z.pc+t := by
  induction go with
  | refl => exact le_rfl
  | tail _ _ _ _ h ih =>
    have := next_rank h
    omega

theorem reset_eq (go : Next w Mixed.program s z) (hp : s.pc = 0) :
    z.data.regs 5 = z.data.regs 3 := by
  have get : Mixed.program[s.pc]? = some (.op (.copy 5 3)) := by rw [hp]; rfl
  unfold Next at go
  rw [step_op get (Op.eval_copy w _),Outcome.next.injEq] at go
  subst z
  simp

theorem transport (a : Emb 7 R) (b : ℕ) (leave : Fin 7 → Cmd R)
    (read : ∀ i, i ≠ 0 → ∀ f, Mixed.program[i]? = some f →
      quiet[b+i]? = some (instr a.idx b leave f)) (hs : s.pc = 1)
    (go : Runs w Mixed.program s z t)
    (bound : t ≤ 7 ∨ t = 8 ∧ z.data.regs 5 ≠ z.data.regs 3) :
    Runs w quiet (state a b s) (state a b z) t := by
  induction go with
  | refl => exact .refl _
  | tail y z n before edge ih =>
    have hn : n ≤ 7 := by omega
    have hy : y.pc ≠ 0 := by
      intro h
      have he := elapsed before
      rw [hs,h] at he
      change 7 ≤ 0+n at he
      exact (bound.resolve_left (by omega)).2 (reset_eq edge h)
    exact .tail _ _ _ _ (ih (.inl hn)) (lift_next a leave (read _ hy) edge)

def comp {m n r : ℕ} (f : Emb m n) (g : Emb n r) : Emb m r where
  idx := g.idx ∘ f.idx
  pack := g.pack ∘ f.pack
  get x i := by simp only [Function.comp_apply,g.get,f.get]
  set x i v := by simp only [Function.comp_apply,g.set,f.set]

def full (a : Reg 7) (z : Reg 76) (y : Reg 7) : Emb 7 R :=
  comp (comp (left 7 a) (left 14 z)) (left 90 y)

def outside (a : Reg 7) (z : Reg 76) (y : Reg 7) (s : State 7) : State R :=
  ⟨s.pc,⟨(full a z y).pack s.data.regs,s.data.mem⟩⟩

theorem outer_run (a : Reg 7) (u : Reg 76) (y : Reg 7) (hs : s.pc = 1)
    (go : Runs w Mixed.program s z t)
    (bound : t ≤ 7 ∨ t = 8 ∧ z.data.regs 5 ≠ z.data.regs 3) :
    Runs w quiet (outside a u y s) (outside a u y z) t := by
  have lookup : ∀ j, j ≠ 0 → ∀ f, Mixed.program[j]? = some f →
      quiet[0+j]? = some (instr headIdx 0 (fun i => .halt (headIdx i)) f) := by
    intro j ne f h
    apply (blocks false).1
    rw [outer,List.getElem?_mapIdx,h,Option.map_some,if_neg ne]
  have tr := transport (full a u y) 0 (fun i => .halt (headIdx i)) lookup hs go bound
  simp only [state,zero_add] at tr
  exact tr

def inside (a : Reg 90) (s : State 7) := state (right 7 a) worker s

theorem inner_run (a : Reg 90) (hs : s.pc = 1)
    (go : Runs w Mixed.program s z t)
    (bound : t ≤ 7 ∨ t = 8 ∧ z.data.regs 5 ≠ z.data.regs 3) :
    Runs w quiet (inside a s) (inside a z) t := by
  refine transport (right 7 a) worker (fun _ => .jump 13) ?_ hs go bound
  intro j ne f h
  apply atInner false
  rw [inner,List.getElem?_mapIdx,h,Option.map_some,if_neg (fun x => ne x.1)]
  rfl

theorem visit (a : Reg 90) (_hs : s.pc = 0) (go : Next w Mixed.program s z) :
    Next w program (inside a s) (inside a z) := by
  refine lift_next (right 7 a) (fun _ => .jump 13) ?_ go
  intro f h
  apply atInner true
  rw [inner,List.getElem?_mapIdx,h,Option.map_some,if_neg (by simp)]
  rfl

end DFVS.Flat.TicketCore
