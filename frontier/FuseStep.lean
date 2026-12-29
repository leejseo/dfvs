import LoadRegs

/-! # Replacing a scalar invocation by ordinary instructions -/
namespace DFVS.Flat.FuseStep
open Cslib.WordRAM
open Relocate
open Induce (Mem)
open RowControl (Bank Cache signal)
open RadixStep (Request)

def args (mode : ℕ) (a b : Arg 19) : Fin 13 → Arg 19 :=
  ![.lit 0,.lit 1,.lit 2,.lit 3,.lit mode,a,b,.reg 18,.lit 0,.lit 1,.lit 0,.lit 0,.lit 0]

def port (p : ℕ) : Fin 13 → Arg 19 :=
  match p with
  | 18 => args 0 (.reg 15) (.reg 16)
  | 25 => args 1 (.reg 17) (.lit 0)
  | 60 => args 2 (.reg 15) (.reg 16)
  | 62 => args 0 (.lit 0) (.lit 0)
  | _ => args 3 (.reg 7) (.lit 0)

def resume (p : ℕ) : Code (19+13) := [.op (.bin .add 18 18 1),.jump (p+1)]

def call (p b : ℕ) : Code (19+13) :=
  setup (port p) ++ (RadixStep.program.map
    (instr (Fin.natAdd 19) (b+13) (fun _ => .jump (b+45))) ++ resume p)

@[simp] theorem call_length (p b : ℕ) : (call p b).length = 47 := by
  rw [call,List.length_append,len,List.length_append,List.length_map,RadixStep.fixed.1]
  rfl

def label : ℕ → Option ℕ
  | 18 => some 68
  | 25 => some 115
  | 60 => some 162
  | 62 => some 209
  | 64 => some 256
  | _ => none

def widen := instr (Fin.castAdd 13 (n := 19)) 0 (fun i => .halt (Fin.castAdd 13 i))

def control : Code (19+13) := RowControl.program.mapIdx fun p f =>
  match label p with
  | none => widen f
  | some b => .jump b

theorem control_length : control.length = 68 := by
  rw [control,List.length_mapIdx,RowControl.fixed.1]

def program : Code (19+13) :=
  control ++ (call 18 68 ++ (call 25 115 ++ (call 60 162 ++ (call 62 209 ++ call 64 256))))

theorem length : program.length = 303 := by simp [program,control_length]

variable {p q t w b j k : ℕ} {x y : Bank} {c : Cache} {M N : Mem}
  {r : Request} {Q : Code (19+13)}

theorem placed (he : label p = some b) : At program b (call p b) := by
  have base : At program 0 (control ++ (call 18 68 ++ (call 25 115 ++
      (call 60 162 ++ (call 62 209 ++ call 64 256))))) := .self _
  have a := base.suffix
  rw [control_length,zero_add] at a
  have c := a.suffix
  rw [call_length] at c
  have d := c.suffix
  rw [call_length] at d
  have e := d.suffix
  rw [call_length] at e
  have f := e.suffix
  rw [call_length] at f
  unfold label at he
  split at he <;> cases he
  · exact a.prefix
  · exact c.prefix
  · exact d.prefix
  · exact e.prefix
  · exact f

theorem arguments (c : Cache) (M : Mem) (j : ℕ) (he : signal x p = some r) :
    ∀ i, (port p i).read (x.data c M j).regs = (RadixStep.entry M j r).data.regs i := by
  unfold signal at he
  split at he <;> cases he <;> intro i <;> fin_cases i <;> rfl

def atRow (c : Cache) (M : Mem) (j p : ℕ) (x : Bank) (z : Reg 13) : State (19+13) :=
  ⟨p,pair (x.data c M j).regs z M⟩

theorem enter (z : Reg 13) (c : Cache) (M : Mem) (j : ℕ) (he : signal x p = some r) :
    ∃ b, At program b (call p b) ∧
      Next w program (atRow c M j p x z) (atRow c M j b x z) := by
  have hl : ∃ b, label p = some b := by
    unfold signal at he
    split at he <;> first | contradiction | exact ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := hl
  have h : p < RowControl.program.length := by
    rw [RowControl.fixed.1]
    unfold label at hb
    split at hb <;> first | contradiction | decide
  refine ⟨b,placed hb,step_jump (s := atRow c M j p x z) (t := b) ?_⟩
  change program[p]? = _
  rw [program,List.getElem?_append_left (by rw [control_length]; rwa [RowControl.fixed.1] at h),
    control,List.getElem?_mapIdx,List.getElem?_eq_getElem h,Option.map_some,hb]

theorem label_none (sil : signal x p = none) : label p = none := by
  unfold label
  split <;> first | rfl | simp [signal] at sil

theorem quiet (z : Reg 13) (a : RowControl.Quiet w c M j p x q y t) :
    Runs w program (atRow c M j p x z) (atRow c M j q y z) t := by
  induction a with
  | done => exact .refl _
  | @cons p q l t x y u sil go _ ih =>
    have hl := label_none sil
    refine .head _ _ _ _ ?_ ih
    have hw : ∀ f, RowControl.program[p]? = some f →
        program[0+p]? = some (widen f) := by
      intro f h
      have atControl := At.first control (call 18 68 ++ (call 25 115 ++
        (call 60 162 ++ (call 62 209 ++ call 64 256))))
      apply atControl
      rw [control,List.getElem?_mapIdx,h,Option.map_some,hl]
    have lifted := lift_next (Q := program) (b := 0) (left 19 z)
      (fun i => .halt (Fin.castAdd 13 i)) hw go
    simp only [state,zero_add] at lifted
    exact lifted

theorem scalar (place : At Q b (call p b)) (z : Reg 13) (sig : signal x p = some r)
    (write : RadixStep.Written w j M r)
    (inc : Next w RowControl.program (x.atPC c N j p) (x.atPC c N (j+1) (p+1)))
    (hn : N = Function.update M j r.maximum) :
    ∃ y t, t ≤ r.cost+15 ∧ Runs w Q (atRow c M j b x z) (atRow c N (j+1) (p+1) x y) t := by
  have h : At Q b (setup (port p) ++ (RadixStep.program.map
      (instr (Fin.natAdd 19) (b+13) (fun _ => .jump (b+45))) ++ resume p)) := place
  have rest := h.suffix
  rw [len] at rest
  have post := rest.suffix
  rw [List.length_map,RadixStep.fixed.1,add_assoc,show 13+32 = 45 by rfl] at post
  let a := (x.data c M j).regs
  let e := RadixStep.entry M j r
  have init := setup_run h.prefix a z e.data.regs M (arguments c M j sig) write.initial.1
  obtain ⟨s,t,run,mem,le,done⟩ := write.trace
  have go := lift_run (right 13 a) (exit := fun _ => .jump (b+45)) rest.prefix run
  obtain ⟨i,pc,_⟩ := exit_code done
  have back : Next w Q (state (right 13 a) (b+13) (s.atPC 22))
      (atRow c N j (b+45) x s.data.regs) := by
    have eq : s.mem = N := mem.trans hn.symm
    have stop : Next w Q (state (right 13 a) (b+13) (s.atPC 22))
        ⟨b+45,data (right 13 a) s.data⟩ := by
      refine step_jump (t := b+45) ?_
      exact rest.prefix _ _ (by rw [List.getElem?_map,pc]; rfl)
    unfold atRow
    rw [← eq]
    exact stop
  have f : RowControl.program[p]? = some (.op (.bin .add 18 18 1)) := by
    unfold signal at sig
    split at sig <;> first | rfl | contradiction
  have carry : Next w Q (atRow c N j (b+45) x s.data.regs)
      (atRow c N (j+1) (b+45+1) x s.data.regs) := by
    have he : Fits w (j+1) := by
      unfold Next step at inc
      simp only [RowControl.Bank.atPC,f,Op.eval_bin] at inc
      split at inc
      next _ h => exact (Data.put_eq_some.mp h).1
      contradiction
    have e : (x.data c N j).set 18 (j+1) = x.data c N (j+1) := RowControl.set_out ..
    refine step_op (o := .bin .add 18 18 1) (post 0 _ rfl) ?_
    rw [Op.eval_bin]
    refine Data.put_eq_some.mpr ⟨he,?_⟩
    exact (put (left 19 s.data.regs) (x.data c N j) 18 (j+1)).trans
      (congrArg (data (left 19 s.data.regs)) e)
  have ret : Next w Q (atRow c N (j+1) (b+45+1) x s.data.regs)
      (atRow c N (j+1) (p+1) x s.data.regs) :=
    step_jump (t := p+1) (post 1 _ rfl)
  have start : Runs w Q (atRow c M j b x z)
      (state (right 13 a) (b+13) (e.atPC 0)) 13 := by
    cases r <;> exact init
  exact ⟨s.data.regs,13+t+1+1+1,by omega,
    (((start.trans go).trans (.single back)).trans (.single carry)).trans (.single ret)⟩

end DFVS.Flat.FuseStep
