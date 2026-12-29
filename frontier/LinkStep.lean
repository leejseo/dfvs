import LinkData

/-!
# Fixed two-instruction expansion and instruction simulation

Every original program counter i is at start + 2*i. Both outcomes
of a branch use this same map. A worker halt places its output in
the scratch register and jumps to the caller's continuation.
-/
namespace DFVS.Flat.Link
open Cslib.WordRAM

variable {r R w W off start ret pc : ℕ} {L : Layout r R}
  {P : Program .standard r} {Q : Program .standard R}
  {s t : State r} {y : Data R} {i : Instr .standard r}

def loc (start pc : ℕ) := start+2*pc

theorem loc_succ (start pc : ℕ) : loc start (pc+1) = loc start pc+2 := by
  unfold loc; omega

def first (L : Layout r R) : Instr .standard r → Op .standard R
  | .op o => prepare L o
  | .halt i => .copy L.temp (L.reg i)
  | _ => .copy L.temp L.temp

def second (L : Layout r R) (start ret : ℕ) : Instr .standard r → Instr .standard R
  | .op o => .op (finish L o)
  | .jump j => .jump (loc start j)
  | .branch c j => .branch (rename L c) (loc start j)
  | .halt _ => .jump ret
  | .rand d s => .rand (L.reg d) (L.reg s)

def compile (L : Layout r R) (start ret : ℕ) (P : Program .standard r) : Program .standard R :=
  P.flatMap (fun i => [.op (first L i),second L start ret i])

theorem length (L : Layout r R) (start ret : ℕ) (P : Program .standard r) :
    (compile L start ret P).length = 2*P.length := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    unfold compile at *
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]
    omega

theorem randFree (L : Layout r R) (start ret : ℕ) (hp : P.IsRandFree) :
    (compile L start ret P).IsRandFree := by
  intro j hj
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hj
  have hr := hp i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · trivial
  cases i <;> exact hr

theorem noWidth (L : Layout r R) (start ret : ℕ) (hp : ¬P.ReadsWidth) :
    ¬(compile L start ret P).ReadsWidth := by
  rintro ⟨j,hj,hread⟩
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hj
  have hr : ¬i.ReadsWidth := fun h => hp ⟨i,hi,h⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · cases i with
    | op o =>
      cases o <;> simp [first,prepare,Instr.ReadsWidth,Op.ReadsWidth,Op.bin] at hread
    | _ => exact hread
  cases i with
  | op o => cases o <;> exact hr hread
  | _ => exact hread

/-- The enclosing program may contain any instructions outside this block. -/
def Linked (L : Layout r R) (start ret : ℕ) (P : Program .standard r)
    (Q : Program .standard R) : Prop :=
  ∀ ⦃pc i⦄, P[pc]? = some i →
    Q[loc start pc]? = some (.op (first L i)) ∧
    Q[loc start pc+1]? = some (second L start ret i)

theorem fetch (L : Layout r R) (start ret : ℕ) (hi : P[pc]? = some i) :
    (compile L start ret P)[2*pc]? = some (.op (first L i)) ∧
    (compile L start ret P)[2*pc+1]? = some (second L start ret i) := by
  induction P generalizing pc with
  | nil => simp at hi
  | cons j P ih =>
    cases pc with
    | zero =>
      have : j = i := by simpa using hi
      subst j
      exact ⟨rfl,rfl⟩
    | succ pc =>
      rw [List.getElem?_cons_succ] at hi
      have h := ih hi
      unfold compile at *
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,
        Nat.mul_succ,List.getElem?_cons_succ]
      exact h

theorem Linked.append (L : Layout r R) (P : Program .standard r)
    (pre post : Program .standard R) (ret : ℕ) :
    Linked L pre.length ret P (pre ++ compile L pre.length ret P ++ post) := by
  intro pc i hi
  have h := (List.getElem?_eq_some_iff.mp hi).choose
  unfold loc
  rw [List.append_assoc,List.getElem?_append_right (by omega),List.getElem?_append_right
      (show pre.length ≤ pre.length+2*pc+1 by omega)]
  rw [List.getElem?_append_left (by rw [length]; omega),
    List.getElem?_append_left (show pre.length+2*pc+1-pre.length <
      (compile L pre.length ret P).length by rw [length]; omega)]
  rw [show pre.length+2*pc-pre.length = 2*pc by omega,
      show pre.length+2*pc+1-pre.length = 2*pc+1 by omega]
  exact fetch L pre.length ret hi

theorem Linked.block (L : Layout r R) (ret : ℕ) (P : Program .standard r) :
    Linked L 0 ret P (compile L 0 ret P) := by
  simpa using Linked.append L P [] [] ret

private theorem start_pad {pc : ℕ} (hp : Q[pc]? = some (.op (.copy L.temp L.temp)))
    (y : Data R) (W : ℕ) : Next W Q ⟨pc,y⟩ ⟨pc+1,y⟩ :=
  step_op (s := ⟨pc,y⟩) hp (pad W L y)

theorem Linked.next (link : Linked L start ret P Q)
    (room : off+2^w ≤ 2^W) (hp : ¬P.ReadsWidth)
    (hx : s.data.Bounded w) (hy : View L w off s.data y) (go : Next w P s t) :
    ∃ z, Runs W Q ⟨loc start s.pc,y⟩ ⟨loc start t.pc,z⟩ 2 ∧
      View L w off t.data z ∧ Frame L w off y z := by
  unfold Next at go
  cases hpc : P[s.pc]? with
  | none => simp [step,hpc] at go
  | some i =>
    obtain ⟨h₁,h₂⟩ := link hpc
    cases i with
    | op o =>
      cases he : o.eval w s.data with
      | none => rw [step_op_fault hpc he] at go; cases go
      | some x =>
        rw [step_op hpc he] at go
        cases go
        have ho : ¬o.ReadsWidth := fun h => hp ⟨_,List.mem_of_getElem? hpc,h⟩
        obtain ⟨m,z,prep,last,v,fr⟩ := hy.eval room hx ho he
        refine ⟨z,?_,v,fr⟩
        simp only [loc_succ]
        exact .head _ _ _ _ (step_op (s := ⟨loc start s.pc,y⟩) h₁ prep)
          (.single (step_op (s := ⟨loc start s.pc+1,m⟩) (o := finish L o) h₂ last))
    | jump j =>
      rw [step_jump hpc] at go
      cases go
      exact ⟨y,.head _ _ _ _ (start_pad (L := L) h₁ y W)
        (.single (step_jump (t := loc start j) h₂)),hy,Frame.refl ..⟩
    | branch c j =>
      rw [step_branch hpc] at go
      cases go
      refine ⟨y,.head _ _ _ _ (start_pad (L := L) h₁ y W) (.single ?_),hy,Frame.refl ..⟩
      unfold Next
      rw [step_branch (c := rename L c) (t := loc start j) h₂]
      by_cases hc : c.Holds s.data
      · rw [if_pos ((hy.holds c).mpr hc),if_pos hc]
      · rw [if_neg ((hy.holds c).not.mpr hc),if_neg hc]
        simp only [loc_succ]
    | halt j => rw [step_halt hpc] at go; cases go
    | rand d a => rw [step_rand hpc] at go; cases go

/-- At return, the final source data still have a view in the caller.
The return word is separate from every register in that view. -/
theorem Linked.halt (link : Linked L start ret P Q)
    (hy : View L w off s.data y) {v : ℕ} (stop : step w P s = .halt v) (W : ℕ) :
    Runs W Q ⟨loc start s.pc,y⟩ ⟨ret,y.set L.temp v⟩ 2 := by
  cases hpc : P[s.pc]? with
  | none => simp [step,hpc] at stop
  | some i =>
    cases i with
    | op o =>
      cases he : o.eval w s.data with
      | none => rw [step_op_fault hpc he] at stop; cases stop
      | some x => rw [step_op hpc he] at stop; cases stop
    | jump j => rw [step_jump hpc] at stop; cases stop
    | branch c j => rw [step_branch hpc] at stop; cases stop
    | rand d a => rw [step_rand hpc] at stop; cases stop
    | halt j =>
      obtain ⟨h₁,h₂⟩ := link hpc
      rw [step_halt hpc] at stop
      cases stop
      have cp : (Op.copy (B := .standard) L.temp (L.reg j)).eval W y =
          some (y.set L.temp (s.data.regs j)) := by rw [Op.eval_copy,hy.regs]
      exact .head _ _ _ _ (step_op (s := ⟨loc start s.pc,y⟩) h₁ cp)
        (.single (step_jump (t := ret) h₂))

end DFVS.Flat.Link
