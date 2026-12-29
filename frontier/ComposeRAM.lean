import LoadRegs

/-! # Sequential composition at selected halting registers

The second program has its own bank initialized by fixed copies
and constants. A selected halt becomes a jump to this setup.
All other halts, including all halts of the second program, remain.
-/
namespace DFVS.Flat.Relocate
open Cslib.WordRAM
open Induce (Mem)

variable {n m w t k v : ℕ} {P : Code n} {Q : Code m} {x y : State n} {a d : State m}
  {i : Fin n} {j : Fin m}

def widen (P : Code n) (m : ℕ) : Code (n+m) :=
  P.map (instr (Fin.castAdd m) 0 (fun i => .halt (Fin.castAdd m i)))

def add (x : State n) (z : Reg m) : State (n+m) :=
  ⟨x.pc,pair x.data.regs z x.data.mem⟩

def resume (x : State n) (P : Code n) (d : State m) : State (n+m) :=
  ⟨P.length+m+d.pc,pair x.data.regs d.data.regs d.data.mem⟩

theorem widen_run (go : Runs w P x y t) (z : Reg m) :
    Runs w (widen P m) (add x z) (add y z) t := by
  have h := lift_run (left n z) (b := 0) (Q := widen P m)
    (exit := fun i => .halt (Fin.castAdd m i)) (At.self _) go
  simp only [state,zero_add] at h
  exact h

theorem widen_halt (stop : P[y.pc]? = some (.halt i)) (z : Reg m) :
    (widen P m)[(add y z).pc]? = some (.halt (Fin.castAdd m i)) := by
  rw [widen,add,List.getElem?_map]
  simp only [stop,Option.map_some,instr]

theorem bounded (h : x.data.Bounded w) (z : Reg m) (hf : ∀ i, Fits w (z i)) :
    (add x z).data.Bounded w := by
  refine ⟨?_,h.2⟩
  intro i
  induction i using Fin.addCases with
  | left i =>
    simp only [add,pair,Fin.append_left]
    exact h.1 i
  | right i =>
    simp only [add,pair,Fin.append_right]
    exact hf i

def dest (P : Code n) (m : ℕ) (use : Fin n → Bool) (i : Fin n) : Cmd (n+m) :=
  if use i then .jump P.length else .halt (Fin.castAdd m i)

def chain (P : Code n) (Q : Code m) (use : Fin n → Bool) (f : Fin m → Arg n) : Code (n+m) :=
  P.map (instr (Fin.castAdd m) 0 (dest P m use)) ++
    (setup f ++ Q.map (instr (Fin.natAdd n) (P.length+m) (fun i => .halt (Fin.natAdd n i))))

variable {use : Fin n → Bool} {f : Fin m → Arg n}

theorem chain_length (P : Code n) (Q : Code m) (use : Fin n → Bool) (f : Fin m → Arg n) :
    (chain P Q use f).length = P.length+(m+Q.length) := by
  simp [chain]

theorem chain_prefix (Q : Code m) (use : Fin n → Bool) (f : Fin m → Arg n)
    (go : Runs w P x y t) (z : Reg m) :
    Runs w (chain P Q use f) (add x z) (add y z) t := by
  have h := lift_run (left n z) (b := 0) (Q := chain P Q use f)
    (exit := dest P m use) (At.first _ _) go
  simp only [state,zero_add] at h
  exact h

theorem chain_dest (Q : Code m) (use : Fin n → Bool) (f : Fin m → Arg n)
    (stop : P[y.pc]? = some (.halt i)) (z : Reg m) :
    (chain P Q use f)[(add y z).pc]? = some (dest P m use i) := by
  change (chain P Q use f)[y.pc]? = _
  rw [chain,List.getElem?_append_left (by
    rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp stop).choose),
    List.getElem?_map,stop]
  rfl

theorem chain_run (use : Fin n → Bool) (f : Fin m → Arg n)
    (go : Runs w P x y t) (stop : P[y.pc]? = some (.halt i)) (hit : use i = true)
    (z : Reg m) (start : a.pc = 0) (mem : y.data.mem = a.data.mem)
    (he : ∀ j, (f j).read y.data.regs = a.data.regs j)
    (hf : a.data.Bounded w) (tr : Runs w Q a d k) :
    Runs w (chain P Q use f) (add x z) (resume y P d) (t+1+m+k) := by
  have jumped : Next w (chain P Q use f) (add y z)
      ⟨P.length,(add y z).data⟩ := by
    refine step_jump ?_
    rw [chain_dest Q use f stop z,dest,if_pos hit]
  have atTail : At (chain P Q use f) P.length (setup f ++
      Q.map (instr (Fin.natAdd n) (P.length+m) (fun i => .halt (Fin.natAdd n i)))) := by
    have e := At.second (P.map (instr (Fin.castAdd m) 0 (dest P m use))) (setup f ++
      Q.map (instr (Fin.natAdd n) (P.length+m) (fun i => .halt (Fin.natAdd n i))))
    rw [List.length_map] at e
    exact e
  have prep : Runs w (chain P Q use f) ⟨P.length,(add y z).data⟩
      (resume y P a) m := by
    have e := setup_run atTail.prefix y.data.regs z a.data.regs y.data.mem he hf.1
    rw [resume,start,add_zero,← mem]
    exact e
  have place := atTail.suffix
  rw [len] at place
  have tail := lift_run (right m y.data.regs)
    (exit := fun i => .halt (Fin.natAdd n i)) place tr
  exact (((chain_prefix Q use f go z).trans (.single jumped)).trans prep).trans tail

theorem chain_halt (use : Fin n → Bool) (f : Fin m → Arg n)
    (y : State n) (P : Code n) (e : Q[d.pc]? = some (.halt j)) :
    (chain P Q use f)[(resume y P d).pc]? = some (.halt (Fin.natAdd n j)) := by
  change (chain P Q use f)[P.length+m+d.pc]? = _
  rw [chain,List.getElem?_append_right (by rw [List.length_map]; omega),
    List.length_map,show P.length+m+d.pc-P.length = m+d.pc by omega,
    List.getElem?_append_right (by rw [len]; omega),len,Nat.add_sub_cancel_left,List.getElem?_map,e]
  rfl

theorem chain_stop (use : Fin n → Bool) (f : Fin m → Arg n) (y : State n)
    (P : Code n) (stop : step w Q d = .halt v) :
    step w (chain P Q use f) (resume y P d) = .halt v := by
  obtain ⟨j,he,hv⟩ := exit_code stop
  rw [step_halt (chain_halt use f y P he)]
  simp only [resume,pair,Fin.append_right,hv]

end DFVS.Flat.Relocate
