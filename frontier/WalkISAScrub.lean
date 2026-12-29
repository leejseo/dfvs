import WalkISAPlacement

/-! # Zeroing the local register image without touching the controller -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Link (Arg Layout Segment)
open TicketPatch (R)
variable {l : List (Fin R)} {i : Fin R} {y : Data R} {w : ℕ}

def blanks (l : List (Fin R)) := l.map (fun i => Arg.const i 0)

theorem zero_ok : Arg.Safe w y (blanks l) := by
  induction l generalizing y with
  | nil => exact trivial
  | cons i l ih => exact ⟨Nat.two_pow_pos _,ih⟩

theorem zero_get : (Arg.eval y (blanks l)).regs i = if i ∈ l then 0 else y.regs i := by
  induction l generalizing y with
  | nil => simp [Arg.eval,blanks]
  | cons j t ih =>
    rw [show blanks (j::t) = Arg.const j 0 :: blanks t by rfl,Arg.eval,ih]
    by_cases p : i = j
    · subst j
      simp [Arg.assign,Arg.value,Arg.dest]
    simp [p,Arg.assign,Arg.value,Arg.dest]

def clearList := (List.finRange 94).map (fun j => registers.reg (Fin.castAdd 14 j))

theorem cleared (i : Fin R) : i ∈ clearList ↔ 168 ≤ i.val ∧ i.val < 262 := by
  simp only [clearList,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    change 168 ≤ 168+j.val ∧ 168+j.val < 262
    omega
  intro h
  refine ⟨⟨i.val-168,by omega⟩,Fin.ext ?_⟩
  change 168+(i.val-168) = i.val
  omega

def fresh := Segment.assignments (blanks clearList)

theorem fresh_good : fresh.Good := Segment.assignments_good _

theorem fresh_run (w : ℕ) (y : Data R) :
    ∃ z, fresh.RunsTo w y z 94 ∧ z.mem = y.mem ∧
      (∀ i : Fin R, 168 ≤ i.val → i.val < 262 → z.regs i = 0) ∧
      (∀ i : Fin R, i.val < 168 ∨ 262 ≤ i.val → z.regs i = y.regs i) := by
  have go := Segment.assign (zero_ok (l:=clearList) (w:=w) (y:=y))
  rw [show (blanks clearList).length = 94 by simp [blanks,clearList]] at go
  refine ⟨_,go,Arg.mem _ _,?_,?_⟩
  · intro i lo hi
    exact zero_get.trans (if_pos ((cleared i).mpr ⟨lo,hi⟩))
  · intro i hi
    exact zero_get.trans (if_neg (by rw [cleared]; omega))

end DFVS.Flat.WalkISA
