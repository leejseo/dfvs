import TicketAccess

/-! # Reading one anchor or one interval directly out of the scheduler's live arrays -/
namespace DFVS.Flat.TicketQuery
open Cslib.WordRAM RowControl
open Induce (Mem)

def front : Program .standard 19 :=
  ((RowControl.program.set 18 (.halt 16)).set 60 (.halt 16)).set 62 (.halt 16)

def code (span : Bool) : Program .standard 19 := front ++ [
  .branch (.eq 7 18) 72, .op (.bin .add 7 7 1), .op (.bin .shiftLeft 8 1 8), .jump 68,
  .op (.bin .mul 9 8 8), .op (.bin .mod 10 6 9),
  if span then .op (.bin .add 7 7 1) else .jump 8,
  .op (.bin .shiftLeft 8 1 8), .op (.bin .mul 11 8 8), .op (.bin .mod 12 6 11),
  .jump 38]

set_option maxRecDepth 3000 in
theorem fixed (span : Bool) : Link.Fixed (code span) := by
  cases span <;> unfold Link.Fixed <;> decide

variable {h b i a j k l n t w : ℕ} {g : Input h b} {M : Mem} {span : Bool} {x y : Bank}

theorem preserved {e : ℕ} (silent : signal x j = none)
    (go : Next w RowControl.program (x.atPC g.cache M i j) (y.atPC g.cache M i e)) :
    Next w (code span) (x.atPC g.cache M i j) (y.atPC g.cache M i e) := by
  have h18 : 18 ≠ j := by rintro rfl; contradiction
  have h60 : 60 ≠ j := by rintro rfl; contradiction
  have h62 : 62 ≠ j := by rintro rfl; contradiction
  have hp : j < RowControl.program.length := by
    by_contra! h
    have he : RowControl.program[(x.atPC g.cache M i j).pc]? = none :=
      List.getElem?_eq_none h
    unfold Next step at go
    rw [he] at go
    contradiction
  have h : (code span)[(x.atPC g.cache M i j).pc]? =
      RowControl.program[(x.atPC g.cache M i j).pc]? := by
    change (code span)[j]? = RowControl.program[j]?
    rw [code,List.getElem?_append_left (by simp only [front,List.length_set]; exact hp),
      front,List.getElem?_set_ne h62,List.getElem?_set_ne h60,List.getElem?_set_ne h18]
  unfold Next step
  rw [h]
  exact go

theorem along {L : List RadixStep.Request} (path : Path g j x k y L n)
    (empty : L = []) (rows : g.rows M) (i : ℕ) (span : Bool) :
    ∃ t ≤ n, Runs g.w (code span) (x.atPC g.cache M i j) (y.atPC g.cache M i k) t := by
  induction path with
  | @go j k t n x y tr le =>
    have quiet := tr M i rows
    refine ⟨t,le,?_⟩
    clear le tr
    induction quiet with
    | done => exact .refl _
    | cons silent step _ ih => exact .head _ _ _ _ (preserved silent step) ih
  | emit => contradiction
  | join _ _ bound left right =>
    obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp empty
    obtain ⟨m,le,go⟩ := left a
    obtain ⟨n,lt,done⟩ := right b
    exact ⟨m+n,by omega,go.trans done⟩

def active (j n : ℕ) : Bank := ⟨n,tower n,0,0,0,0,j,0,0,0,0⟩

abbrev At (g : Input h b) (M : Mem) (i pc : ℕ) (x : Bank) := x.atPC g.cache M i pc

theorem advance (hi : i ≤ levels g.p.H) (hn : n < i) (M : Mem) (j : ℕ) :
    Runs g.w (code span) (At g M i 68 (active j n)) (At g M i 68 (active j (n+1))) 4 := by
  let x := active j n
  let y := {x with i := n+1}
  have r : Next g.w (code span) (At g M i 68 x) (At g M i 69 x) := by
    unfold Next
    rw [step_branch (c := .eq 7 18) (t := 72) rfl,
      if_neg (show ¬(Cond.eq 7 18).Holds (At g M i 68 x).data from hn.ne)]
    rfl
  have s : Next g.w (code span) (At g M i 69 x) (At g M i 70 y) := by
    refine step_op (s := At g M i 69 x) (o := .bin .add 7 7 1) rfl ?_
    change (x.data g.cache M i).put g.w 7 (n+1) = _
    rw [Data.put_of_fits (g.level.of_le (hn.trans_le hi)),set_i]
  have a : Next g.w (code span) (At g M i 70 y) (At g M i 71 (active j (n+1))) := by
    refine step_op (s := At g M i 70 y) (o := .bin .shiftLeft 8 1 8) rfl ?_
    change (y.data g.cache M i).put g.w 8 (1 <<< tower n) = _
    rw [shift,Data.put_of_fits (g.tower (hn.trans_le hi)),set_t]
    rfl
  exact .head _ _ _ _ r (.head _ _ _ _ s (.head _ _ _ _ a
    (.single (step_jump (s := At g M i 71 (active j (n+1))) (t := 68) rfl))))

def main (g : Input h b) (j i : ℕ) :=
  {active j i with u := period i,ru := g.p.r%period i}

theorem arrive (hi : i ≤ levels g.p.H) (M : Mem) (j : ℕ) :
    Runs g.w (code span) (At g M i 68 (active j 0)) (At g M i 74 (main g j i)) (4*i+3) := by
  have gen (n : ℕ) (hn : n ≤ i) :
      Runs g.w (code span) (At g M i 68 (active j 0)) (At g M i 68 (active j n)) (4*n) := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      rw [Nat.mul_succ]
      exact (ih (by omega)).trans (advance hi hn M j)
  let x := active j i
  let y := {x with u := period i}
  have test : Next g.w (code span) (At g M i 68 x) (At g M i 72 x) := by
    unfold Next
    rw [step_branch (c := .eq 7 18) (t := 72) rfl,if_pos (by rfl)]
    rfl
  have mul : Next g.w (code span) (At g M i 72 x) (At g M i 73 y) := by
    refine step_op (s := At g M i 72 x) (o := .bin .mul 9 8 8) rfl ?_
    change (x.data g.cache M i).put g.w 9 (tower i * tower i) = _
    rw [square,Data.put_of_fits (g.period hi),set_u]
  have red : Next g.w (code span) (At g M i 73 y) (At g M i 74 (main g j i)) := by
    refine step_op (s := At g M i 73 y) (o := .bin .mod 10 6 9) rfl ?_
    change (y.data g.cache M i).put g.w 10 (g.p.r%period i) = _
    rw [Data.put_of_fits ((g.period hi).of_le (Nat.mod_lt _ (period_pos _)).le),set_ru]
    rfl
  exact (gen i le_rfl).trans (.head _ _ _ _ test (.head _ _ _ _ mul (.single red)))

end DFVS.Flat.TicketQuery
