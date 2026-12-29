import DFVS.RamRec
import Mathlib.Tactic.FinCases
import CslibFrontier.Computability.WordRAM.Defs

/-!
# Fixed Word-RAM instructions for the recursive DFVS control

This is a controller with two external operations. The indexed routines
at the split and join ports still act on typed graphs and masks. The
six-word frames store the scalar fields and a link to the corresponding
typed data. A sibling reuses the same record. No opaque object is cast
to a word and no address depends on the total number of calls.
-/

namespace DFVS.Flat.Control

open Cslib.WordRAM
open Indexed.RecControl

/-- Registers 0,1 are constants, 2 the first free cell, 3,4,5 the budget,
fuel and empty flag, 6 the answer bit. Register 7 holds split success or
the frame phase. Registers 8,9 carry the two child empty flags (8 later
holds left success), 10 is the cursor, 11 the child budget or static link.
The split and join ports occur just before the jumps at 2 and 45. -/
def program : Program .standard 12 := [
  .branch (.eq 4 0) 21, .branch (.lt 0 5) 23, .jump 3, .branch (.eq 7 0) 21,
  -- 4. Save one frame and descend left.
  .op (.copy 10 2), .op (.bin .sub 4 4 1),
  .op (.store 2 3), .op (.bin .add 2 2 1),
  .op (.store 2 4), .op (.bin .add 2 2 1),
  .op (.store 2 11), .op (.bin .add 2 2 1),
  .op (.store 2 9), .op (.bin .add 2 2 1),
  .op (.store 2 0), .op (.bin .add 2 2 1),
  .op (.store 2 10), .op (.bin .add 2 2 1),
  .op (.copy 3 11), .op (.copy 5 8), .jump 0,
  -- 21. Failure or empty graph.
  .op (.copy 6 0), .jump 25, .op (.copy 6 1), .jump 25,
  -- 25. Outer return, or recover the top frame and test its phase.
  .branch (.eq 2 0) 46, .op (.copy 10 2), .op (.bin .sub 10 10 1),
  .op (.load 11 10), .op (.bin .sub 10 10 1), .op (.load 7 10),
  .branch (.eq 7 1) 41,
  -- 32. Replace the current frame and descend right.
  .op (.store 10 1), .op (.bin .sub 10 10 1), .op (.load 5 10),
  .op (.store 10 6), .op (.bin .sub 10 10 1), .op (.load 3 10),
  .op (.bin .sub 10 10 1), .op (.load 4 10), .jump 0,
  -- 41. Recover both answers and the old budget, then pop and join.
  .op (.bin .sub 10 10 1), .op (.load 8 10), .op (.copy 2 11),
  .op (.load 3 2), .jump 25, .halt 6]

theorem length : program.length = 47 := rfl

theorem deterministic : program.IsRandFree ∧ ¬program.ReadsWidth := by
  simp [program, Program.IsRandFree, Instr.IsRandFree, Program.ReadsWidth, Instr.ReadsWidth,
    Op.ReadsWidth, Op.bin]

/-- Named register contents at block boundaries. -/
structure Bank where
  mem : ℕ → ℕ
  sp : ℕ
  k : ℕ
  fuel : ℕ
  empty : ℕ
  ans : ℕ
  flag : ℕ
  a : ℕ
  b : ℕ
  cur : ℕ
  link : ℕ

def Bank.data (d : Bank) : Data 12 :=
  ⟨![0,1,d.sp,d.k,d.fuel,d.empty,d.ans,d.flag,d.a,d.b,d.cur,d.link],d.mem⟩

def Bank.set (d : Bank) (i : Fin 12) (v : ℕ) : Bank :=
  match i.val with
  | 2 => {d with sp := v}
  | 3 => {d with k := v}
  | 4 => {d with fuel := v}
  | 5 => {d with empty := v}
  | 6 => {d with ans := v}
  | 7 => {d with flag := v}
  | 8 => {d with a := v}
  | 9 => {d with b := v}
  | 10 => {d with cur := v}
  | 11 => {d with link := v}
  | _ => d

theorem Bank.set_data (d : Bank) (i : Fin 12) (v : ℕ) (hi : 2 ≤ i.val) :
    d.data.set i v = (d.set i v).data := by
  apply Data.ext
  · funext u
    fin_cases i <;> first | (exfalso; exact (by decide : ¬ 2 ≤ (0 : Fin 12).val) hi) | (exfalso; exact (by decide : ¬ 2 ≤ (1 : Fin 12).val) hi) | (fin_cases u <;> rfl)
  · fin_cases i <;> rfl

variable {w q i j n : ℕ} {x y : Bank}

abbrev Run (w i : ℕ) (x : Bank) (j : ℕ) (y : Bank) (n : ℕ) :=
  Runs w program ⟨i,x.data⟩ ⟨j,y.data⟩ n

private theorem jump (t : ℕ) (h : program[i]? = some (.jump t))
    (k : Run w t x j y n) : Run w i x j y (n+1) :=
  k.head _ _ _ _ (step_jump (s := ⟨i,x.data⟩) h)

private theorem yes (c : Cond 12) (t : ℕ) (h : program[i]? = some (.branch c t))
    (hc : c.Holds x.data) (k : Run w t x j y n) : Run w i x j y (n+1) := by
  refine k.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨i,x.data⟩) h, if_pos hc]

private theorem no (c : Cond 12) (t : ℕ) (h : program[i]? = some (.branch c t))
    (hc : ¬c.Holds x.data) (k : Run w (i+1) x j y n) : Run w i x j y (n+1) := by
  refine k.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨i,x.data⟩) h, if_neg hc]

private theorem copy (d s : Fin 12) (h : program[i]? = some (.op (.copy d s)))
    (hd : 2 ≤ d.val) (k : Run w (i+1) (x.set d (x.data.regs s)) j y n) :
    Run w i x j y (n+1) := by
  refine k.head _ _ _ _ (step_op (s := ⟨i,x.data⟩) h ?_)
  rw [Op.eval_copy,Bank.set_data _ _ _ hd]

private theorem store (a s : Fin 12) (h : program[i]? = some (.op (.store a s)))
    (k : Run w (i+1) {x with mem := Function.update x.mem (x.data.regs a) (x.data.regs s)}
      j y n) : Run w i x j y (n+1) :=
  k.head _ _ _ _ (step_op (s := ⟨i,x.data⟩) h rfl)

private theorem write (a s : Fin 12) (u v : ℕ)
    (h : program[i]? = some (.op (.store a s))) (ha : x.data.regs a = u) (hs : x.data.regs s = v)
    (k : Run w (i+1) {x with mem := Function.update x.mem u v} j y n) : Run w i x j y (n+1) := by
  subst u v
  exact store a s h k

private theorem load (d a : Fin 12) (v : ℕ) (h : program[i]? = some (.op (.load d a)))
    (hd : 2 ≤ d.val) (hv : x.mem (x.data.regs a) = v)
    (k : Run w (i+1) (x.set d v) j y n) : Run w i x j y (n+1) := by
  refine k.head _ _ _ _ (step_op (s := ⟨i,x.data⟩) h ?_)
  rw [Op.eval_load,Bank.set_data _ _ _ hd,← hv]
  rfl

private theorem arith (op : BinOp) (d : Fin 12) (v : ℕ)
    (h : program[i]? = some (.op (.bin op d d 1))) (hd : 2 ≤ d.val)
    (hv : op.eval (x.data.regs d) 1 = v) (hw : Fits w v)
    (k : Run w (i+1) (x.set d v) j y n) : Run w i x j y (n+1) := by
  refine k.head _ _ _ _ (step_op (s := ⟨i,x.data⟩) h ?_)
  rw [Op.eval_bin,show x.data.regs 1 = 1 by rfl,hv, Data.put_of_fits hw,
    Bank.set_data _ _ _ hd]


private theorem no_fuel (hf : x.fuel = 0) :
    Run w 0 x 25 {x with ans := 0} 3 := by
  refine yes (.eq 4 0) 21 rfl hf ?_
  refine copy 6 0 rfl (by decide) ?_
  refine jump 25 rfl ?_
  exact .refl _

private theorem empty (hf : x.fuel ≠ 0) (he : 0 < x.empty) :
    Run w 0 x 25 {x with ans := 1} 4 := by
  refine no (.eq 4 0) 21 rfl hf ?_
  refine yes (.lt 0 5) 23 rfl he ?_
  refine copy 6 1 rfl (by decide) ?_
  refine jump 25 rfl ?_
  exact .refl _

private theorem offer (hf : x.fuel ≠ 0) (he : x.empty = 0) :
    Run w 0 x 2 x 2 := by
  refine no (.eq 4 0) 21 rfl hf ?_
  refine no (.lt 0 5) 23 rfl (Nat.not_lt.mpr he.le) ?_
  exact .refl _

private theorem failed (hf : x.flag = 0) :
    Run w 2 x 25 {x with ans := 0} 4 := by
  refine jump 3 rfl ?_
  refine yes (.eq 7 0) 21 rfl hf ?_
  refine copy 6 0 rfl (by decide) ?_
  refine jump 25 rfl ?_
  exact .refl _

open Function (update)

def saved (x : Bank) : ℕ → ℕ :=
  let m := update x.mem x.sp x.k
  let m := update m (x.sp + 1) (x.fuel - 1)
  let m := update m (x.sp + 2) x.link
  let m := update m (x.sp + 3) x.b
  let m := update m (x.sp + 4) 0
  update m (x.sp + 5) x.sp

def descend (x : Bank) : Bank :=
  { x with mem := saved x, sp := x.sp + 6, k := x.link, fuel := x.fuel - 1, empty := x.a, cur := x.sp }

private theorem fork (hf : x.flag ≠ 0) (fit : Fits w x.fuel) (room : Fits w (x.sp+6)) :
    Run w 2 x 0 (descend x) 19 := by
  refine jump 3 rfl ?_
  refine no (.eq 7 0) 21 rfl hf ?_
  refine copy 10 2 rfl (by decide) ?_
  refine arith .sub 4 (x.fuel-1) rfl (by decide) rfl (fit.of_le (Nat.sub_le _ _)) ?_
  refine store 2 3 rfl ?_
  refine arith .add 2 (x.sp+1) rfl (by decide) rfl (room.of_le (by omega)) ?_
  refine store 2 4 rfl ?_
  refine arith .add 2 (x.sp+2) rfl (by decide) rfl (room.of_le (by omega)) ?_
  refine store 2 11 rfl ?_
  refine arith .add 2 (x.sp+3) rfl (by decide) rfl (room.of_le (by omega)) ?_
  refine store 2 9 rfl ?_
  refine arith .add 2 (x.sp+4) rfl (by decide) rfl (room.of_le (by omega)) ?_
  refine store 2 0 rfl ?_
  refine arith .add 2 (x.sp+5) rfl (by decide) rfl (room.of_le (by omega)) ?_
  refine store 2 10 rfl ?_
  refine arith .add 2 (x.sp+6) rfl (by decide) rfl room ?_
  refine copy 3 11 rfl (by decide) ?_
  refine copy 5 8 rfl (by decide) ?_
  refine jump 0 rfl ?_
  exact .refl _


/-- A live six-word frame starting at cell u. The last word is a static
link to the parent slot. The two phases share the fourth field. -/
structure Frame (m : ℕ → ℕ) (u k f c r phase : ℕ) : Prop where
  budget : m u = k
  fuel : m (u+1) = f
  child : m (u+2) = c
  aux : m (u+3) = r
  tag : m (u+4) = phase
  link : m (u+5) = u

variable {u k f c a phase : ℕ}

private theorem no_parent (hs : x.sp = 0) : Run w 25 x 46 x 1 := by
  refine yes (.eq 2 0) 46 rfl hs ?_
  exact .refl _

def inspect (x : Bank) (u phase : ℕ) : Bank :=
  {x with cur := u+4, flag := phase, link := u}

private theorem parent (hs : x.sp = u+6) (fit : Fits w x.sp)
    (h : Frame x.mem u k f c a phase) : Run w 25 x 31 (inspect x u phase) 6 := by
  have he : x.sp ≠ 0 := by omega
  refine no (.eq 2 0) 46 rfl he ?_
  refine copy 10 2 rfl (by decide) ?_
  refine arith .sub 10 (u+5) rfl (by decide)
    (show x.sp - 1 = u+5 by omega) (fit.of_le (by omega)) ?_
  refine load 11 10 u rfl (by decide) h.link ?_
  refine arith .sub 10 (u+4) rfl (by decide) rfl (fit.of_le (by omega)) ?_
  refine load 7 10 phase rfl (by decide) h.tag ?_
  exact .refl _

def switch (x : Bank) (u f c a : ℕ) : Bank :=
  {x with
    mem := update (update x.mem (u+4) 1) (u+3) x.ans
    k := c, fuel := f, empty := a, cur := u+1, flag := 0, link := u}

private theorem sibling_tail (hs : x.sp = u+6) (fit : Fits w x.sp)
    (h : Frame x.mem u k f c a 0) :
    Run w 36 {switch x u f c a with k := x.k, fuel := x.fuel, cur := u+3}
      0 (switch x u f c a) 5 := by
  have hc : update (update x.mem (u+4) 1) (u+3) x.ans (u+2) = c := by simp [h.child]
  have hf : update (update x.mem (u+4) 1) (u+3) x.ans (u+1) = f := by simp [h.fuel]
  refine arith .sub 10 (u+2) rfl (by decide) rfl (fit.of_le (by omega)) ?_
  refine load 3 10 c rfl (by decide) hc ?_
  refine arith .sub 10 (u+1) rfl (by decide) rfl (fit.of_le (by omega)) ?_
  refine load 4 10 f rfl (by decide) hf ?_
  refine jump 0 rfl ?_
  exact .refl _

private theorem sibling (hs : x.sp = u+6) (fit : Fits w x.sp)
    (h : Frame x.mem u k f c a 0) : Run w 25 x 0 (switch x u f c a) 16 := by
  have hr := parent hs fit h
  suffices h' : Run w 31 (inspect x u 0) 0 (switch x u f c a) 10 from hr.trans h'
  suffices h'' : Run w 31 (inspect x u 0) 36
      {switch x u f c a with k := x.k, fuel := x.fuel, cur := u+3} 5
    from h''.trans (sibling_tail hs fit h)
  have ha : update x.mem (u+4) 1 (u+3) = a := by simp [h.aux]
  refine no (.eq 7 1) 41 rfl (show (0 : ℕ) ≠ 1 by decide) ?_
  refine write 10 1 (u+4) 1 rfl rfl rfl ?_
  refine arith .sub 10 (u+3) rfl (by decide) rfl (fit.of_le (by omega)) ?_
  refine load 5 10 a rfl (by decide) ha ?_
  refine write 10 6 (u+3) x.ans rfl rfl rfl ?_
  exact .refl _

def pop (x : Bank) (u k a : ℕ) : Bank :=
  {x with sp := u, k := k, a := a, flag := 1, link := u, cur := u+3}

private theorem returning (hs : x.sp = u+6) (fit : Fits w x.sp)
    (h : Frame x.mem u k f c a 1) : Run w 25 x 45 (pop x u k a) 11 := by
  have hr := parent hs fit h
  suffices h' : Run w 31 (inspect x u 1) 45 (pop x u k a) 5 from hr.trans h'
  refine yes (.eq 7 1) 41 rfl rfl ?_
  refine arith .sub 10 (u+3) rfl (by decide) rfl (fit.of_le (by omega)) ?_
  refine load 8 10 a rfl (by decide) h.aux ?_
  refine copy 2 11 rfl (by decide) ?_
  refine load 3 2 k rfl (by decide) h.budget ?_
  exact .refl _

private theorem join_return : Run w 45 x 25 x 1 := by
  refine jump 25 rfl ?_
  exact .refl _


variable {V R : Type}

def flag (v : Answer V) : ℕ := v.isSome.toNat
def test (t : Indexed.RecControl.Task V) : ℕ := t.d.vs.isEmpty.toNat

private theorem bit_fit (b : Bool) (hw : Fits w 1) : Fits w b.toNat := by
  cases b
  · exact hw.of_le (Nat.zero_le _)
  · exact hw

/-- Contents of a typed object slot outside word memory. A parent graph
and its three masks persist across both phases. The pending graph gives
way to the result mask from the left child. Its success bit lives on the
word stack. The dictionaries and correctness proofs are type information. -/
inductive Objects : Type 1 where
  | pending {V W : Type} (d : Indexed.Data V) (S A B : Indexed.Mask V) (b : Indexed.Data W)
  | answered {V W : Type} (d : Indexed.Data V) (S A B : Indexed.Mask V) (a : Indexed.Mask W)

def waiting (p : Parent V) (b : Indexed.RecControl.Task p.R) : Objects :=
  .pending p.task.d p.plan.S p.plan.A p.plan.B b.d

def completed (p : Parent V) (a : Answer p.L) : Objects :=
  .answered p.task.d p.plan.S p.plan.A p.plan.B (a.getD Indexed.zero)

def arena : {V : Type} → Stack R V → ℕ → Option Objects
  | _, .base => fun _ => none
  | _, .left p b s => update (arena s) (6*s.height) (some (waiting p b))
  | _, .right p a s => update (arena s) (6*s.height) (some (completed p a))

theorem arena_free (s : Stack R V) (i : ℕ) (hi : 6*s.height ≤ i) : arena s i = none := by
  induction s with
  | base => rfl
  | left p b s ih =>
    rw [Stack.height] at hi
    rw [arena, Function.update_of_ne (by omega : i ≠ 6*s.height)]
    exact ih (by omega)
  | right p a s ih =>
    rw [Stack.height] at hi
    rw [arena, Function.update_of_ne (by omega : i ≠ 6*s.height)]
    exact ih (by omega)

/-- All live frame fields. No initial value for free cells is required. -/
def Packed (m : ℕ → ℕ) : {V : Type} → Stack R V → Prop
  | _, .base => True
  | _, .left p b s => Packed m s ∧
    Frame m (6*s.height) p.task.k b.fuel b.k (test b) 0 ∧
    b.fuel = p.task.fuel-1 ∧ b.k = p.plan.budget
  | _, .right p a s => Packed m s ∧
    Frame m (6*s.height) p.task.k (p.task.fuel-1) p.plan.budget (flag a) 1

theorem Frame.agree {m m' : ℕ → ℕ} (h : Frame m u k f c a phase)
    (eq : ∀ i < u+6, m' i = m i) : Frame m' u k f c a phase := by
  constructor <;> rw [eq _ (by omega)]
  exact h.budget
  exact h.fuel
  exact h.child
  exact h.aux
  exact h.tag
  exact h.link

theorem Packed.agree {m m' : ℕ → ℕ} {s : Stack R V} (h : Packed m s)
    (eq : ∀ i < 6*s.height, m' i = m i) : Packed m' s := by
  induction s with
  | base => trivial
  | left p b s ih =>
    rw [Stack.height] at eq
    exact ⟨ih h.1 (fun i hi => eq i (by omega)),
      h.2.1.agree (fun i hi => eq i (by omega)),h.2.2⟩
  | right p a s ih =>
    rw [Stack.height] at eq
    exact ⟨ih h.1 (fun i hi => eq i (by omega)),h.2.agree (fun i hi => eq i (by omega))⟩

theorem save_frame (x : Bank) : Frame (saved x) x.sp x.k (x.fuel-1) x.link x.b 0 := by
  constructor <;> simp [saved]

theorem save_lower (x : Bank) (i : ℕ) (hi : i < x.sp) : saved x i = x.mem i := by
  simp only [saved]
  repeat rw [Function.update_of_ne (by omega)]

theorem switch_frame (h : Frame x.mem u k f c a 0) :
    Frame (switch x u f c a).mem u k f c x.ans 1 := by
  constructor <;> simp [switch,h.budget,h.fuel,h.child,h.link]

theorem switch_lower (x : Bank) (i : ℕ) (hi : i < u) :
    (switch x u f c a).mem i = x.mem i := by
  simp only [switch]
  repeat rw [Function.update_of_ne (by omega)]

def pc : Machine R → ℕ
  | .enter .. => 0
  | .ret .. => 25
  | .done _ => 46

def Rep (w : ℕ) (d : Bank) (m : Machine R) : Prop :=
  d.data.Bounded w ∧ d.sp = 6*m.height ∧
    match m with
    | .enter t s => Packed d.mem s ∧ d.k = t.k ∧ d.fuel = t.fuel ∧ d.empty = test t
    | .ret v s => Packed d.mem s ∧ d.ans = flag v
    | .done v => d.ans = flag v


/-- Registers supplied at the first port, using the actual indexed split
and both certified induces. No change to the word stack or other registers. -/
def prepare (x : Bank) (t : Indexed.RecControl.Task V) : Bank :=
  match t.split.val with
  | none => {x with flag := 0}
  | some p =>
    { x with
      flag := 1
      a := test (t.child p.A p.budget)
      b := test (t.child p.B p.budget)
      link := p.budget }

def answer (x : Bank) (p : Parent V) (a : Answer p.L) (b : Answer p.R) : Bank :=
  {x with ans := flag (p.join a b).val}

private theorem Bank.bounded {d : Bank} {v : ℕ} (hx : d.data.Bounded w)
    (r : Fin 12) (hr : 2 ≤ r.val) (hv : Fits w v) : (d.set r v).data.Bounded w := by
  rw [← Bank.set_data _ _ _ hr]
  exact hx.set hv

private theorem prepare_fit (hx : x.data.Bounded w) (hw : Fits w 1)
    (t : Indexed.RecControl.Task V) (hk : Fits w t.k) :
    (prepare x t).data.Bounded w := by
  unfold prepare
  cases hs : t.split.val with
  | none => exact Bank.bounded hx 7 (by decide) (hw.of_le (Nat.zero_le _))
  | some p =>
    let _ := t.ty
    let _ := t.eq
    have hp : p.budget ≤ t.k := Indexed.Data.split_budget t.hd hs
    have hf := Bank.bounded hx 7 (by decide) hw
    have ha := Bank.bounded hf 8 (by decide) (show Fits w (test (t.child p.A p.budget)) from bit_fit _ hw)
    have hb := Bank.bounded ha 9 (by decide) (show Fits w (test (t.child p.B p.budget)) from bit_fit _ hw)
    exact Bank.bounded hb 11 (by decide) (hk.of_le hp)

private theorem answer_fit (hx : x.data.Bounded w) (hw : Fits w 1)
    (p : Parent V) (a : Answer p.L) (b : Answer p.R) : (answer x p a b).data.Bounded w :=
  Bank.bounded hx 6 (by decide) (show Fits w (flag (p.join a b).val) from bit_fit _ hw)

/-- The Word-RAM segments for one first-order control event. At a port
only the specified external register writes are admitted. The last
instruction at PC 46 is accounted for separately. -/
inductive Segment (w : ℕ) : Machine R → Bank → Bank → ℕ → Prop where
  | leaf {V : Type} {t : Indexed.RecControl.Task V} {s : Stack R V} {x y : Bank} {n : ℕ}
      (skip : t.fuel = 0 ∨ t.d.vs.isEmpty = true) (run : Run w 0 x 25 y n) :
      Segment w (.enter t s) x y n
  | split {V : Type} {t : Indexed.RecControl.Task V} {s : Stack R V} {x y : Bank} {n j : ℕ}
      (gate : t.fuel ≠ 0 ∧ t.d.vs.isEmpty ≠ true)
      (before : Run w 0 x 2 x 2) (bounded : (prepare x t).data.Bounded w)
      (after : Run w 2 (prepare x t) j y n) (target : j = pc (tick (.enter t s))) :
      Segment w (.enter t s) x y (2+n)
  | right {V : Type} {p : Parent V} {b : Indexed.RecControl.Task p.R} {s : Stack R V} {a : Answer p.L}
      {x y : Bank} (run : Run w 25 x 0 y 16)
      (read : arena (.left p b s) y.link = some (waiting p b))
      (replace : arena (.right p a s) = update (arena (.left p b s)) y.link (some (completed p a))) :
      Segment w (.ret a (.left p b s)) x y 16
  | join {V : Type} {p : Parent V} {a : Answer p.L} {s : Stack R V} {b : Answer p.R}
      {x y : Bank} (run : Run w 25 x 45 y 11)
      (read : arena (.right p a s) y.link = some (completed p a))
      (inputs : y.sp = 6*s.height ∧ y.k = p.task.k ∧ y.a = flag a ∧ y.ans = flag b)
      (bounded : (answer y p a b).data.Bounded w)
      (after : Run w 45 (answer y p a b) 25 (answer y p a b) 1) :
      Segment w (.ret b (.right p a s)) x (answer y p a b) 12
  | finish {v : Answer R} {x : Bank} (run : Run w 25 x 46 x 1) :
      Segment w (.ret v .base) x x 1
  | idle {v : Answer R} {x : Bank} : Segment w (.done v) x x 0

/-- The width depends on the root fuel and budget, never on the total
number of executed transitions. -/
def width (F K : ℕ) := (6*F+K+1).log2 + 1

theorem width_fit (F K : ℕ) : Fits (width F K) (6*F+K+1) :=
  (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)

variable {F K : ℕ} {m : Machine R}


/-- Exact cost of the Word-RAM instructions of one event, excluding
the final halt. This count is a specification and is never a register. -/
def cycles : Machine R → ℕ
  | .enter t _ =>
    if t.fuel = 0 then 3 else if t.d.vs.isEmpty then 4
    else match t.split.val with
      | none => 6
      | some _ => 21
  | .ret _ .base => 1
  | .ret _ (.left ..) => 16
  | .ret _ (.right ..) => 12
  | .done _ => 0

/-- The caller can keep unrelated data above both stack tops. -/
def Protected (x y : Bank) : Prop := ∀ i, x.sp ≤ i → y.sp ≤ i → y.mem i = x.mem i

private theorem entering (t : Indexed.RecControl.Task V) (s : Stack R V)
    (hr : Fits w (6*F+K+1)) (hs : (Machine.enter t s).Safe F K)
    (hx : Rep w x (.enter t s)) :
    ∃ y, Segment w (.enter t s) x y (cycles (.enter t s)) ∧ Protected x y ∧ Rep w y (tick (.enter t s)) := by
  obtain ⟨ht,hk,_⟩ := hs
  obtain ⟨bound,sp,pack,budget,fuel,emp⟩ := hx
  change x.sp = 6*s.height at sp
  simp only [tick, cycles, branch]
  by_cases hf : t.fuel = 0
  · have go := no_fuel (w := w) (fuel.trans hf)
    simp only [if_pos hf]
    exact ⟨_,.leaf (.inl hf) go,fun _ _ _ => rfl,go.bounded bound,sp,pack,rfl⟩
  simp only [if_neg hf]
  by_cases he : t.d.vs.isEmpty = true
  · have go := empty (w := w) (fuel ▸ hf : x.fuel ≠ 0) (by simp [emp,test,he])
    simp only [if_pos he]
    exact ⟨_,.leaf (.inr he) go,fun _ _ _ => rfl,go.bounded bound,sp,pack,rfl⟩
  simp only [if_neg he]
  have enter := offer (x := x) (w := w) (by rw [fuel]; exact hf) (by simp [emp,test,he])
  have hp := prepare_fit bound (hr.of_le (by omega)) t (hr.of_le (by omega))
  cases h : t.split.val with
  | none =>
    have go := failed (x := prepare x t) (w := w) (by simp [prepare,h])
    refine ⟨_,.split ⟨hf,he⟩ enter hp go ?_,?_,go.bounded hp,?_,?_,rfl⟩
    · simp [tick,branch,hf,he,h,pc]
    · intro i _ _; simp [prepare,h]
    · simpa [prepare,h,Machine.height] using sp
    · simpa [prepare,h] using pack
  | some p =>
    have prep : (prepare x t).sp = x.sp := by simp [prepare,h]
    have room : Fits w ((prepare x t).sp+6) := by rw [prep]; exact hr.of_le (by omega)
    have go := fork (x := prepare x t) (by simp [prepare,h]) (hp.1 4) room
    refine ⟨_,.split ⟨hf,he⟩ enter hp go ?_,?_,go.bounded hp,?_,⟨?_,?_,rfl,rfl⟩,?_,?_,?_⟩
    · simp [tick,branch,hf,he,h,pc]
    · intro i _ hi
      change (prepare x t).sp+6 ≤ i at hi
      change saved (prepare x t) i = x.mem i
      simp only [saved]
      repeat rw [Function.update_of_ne (by omega)]
      simp [prepare,h]
    · simp [descend,prep,sp,Machine.height,Stack.height,Nat.mul_add]
    · apply pack.agree
      intro i hi
      change saved (prepare x t) i = _
      rw [save_lower _ _ (by omega)]
      simp [prepare,h]
    · have fr := save_frame (prepare x t)
      change Frame (saved (prepare x t)) (6*s.height) t.k (t.fuel-1) p.budget
        (test (t.child p.B p.budget)) 0
      rw [← sp,← prep]
      simpa only [prepare,h,budget,fuel] using fr
    · simp [descend,prepare,h,Indexed.RecControl.Task.child]
    · simp [descend,prepare,h,Indexed.RecControl.Task.child,fuel]
    · simp [descend,prepare,h]

theorem advance (hr : Fits w (6*F+K+1)) (hs : m.Safe F K) (hx : Rep w x m) :
    ∃ y, Segment w m x y (cycles m) ∧ Protected x y ∧ Rep w y (tick m) := by
  cases m with
  | done => exact ⟨x,.idle,fun _ _ _ => rfl,hx⟩
  | enter t s => exact entering t s hr hs hx
  | ret v s =>
    obtain ⟨bound,sp,pack,out⟩ := hx
    have fit : Fits w x.sp := bound.1 2
    cases s with
    | base =>
      have go := no_parent (w := w) sp
      exact ⟨_,.finish go,fun _ _ _ => rfl,bound,sp,out⟩
    | left p b s =>
      change x.sp = 6*(s.height+1) at sp
      obtain ⟨old,fr,hf,hk⟩ := pack
      have go := sibling (by omega : x.sp = 6*s.height+6) fit fr
      refine ⟨_,.right go ?_ ?_,?_,go.bounded bound,sp,⟨?_,?_⟩,rfl,rfl,rfl⟩
      · simp [switch,arena]
      · simp [switch,arena]
      · intro i hi _
        simp only [switch]
        repeat rw [Function.update_of_ne (by omega)]
      · exact old.agree (switch_lower x)
      · have h' := switch_frame fr
        rw [← hf,← hk,← out]
        exact h'
    | right p a s =>
      change x.sp = 6*(s.height+1) at sp
      obtain ⟨old,fr⟩ := pack
      have go := returning (by omega : x.sp = 6*s.height+6) fit fr
      have hb := answer_fit (go.bounded bound) (hr.of_le (by omega)) p a v
      refine ⟨_,.join go ?_ ⟨rfl,rfl,rfl,out⟩ hb join_return,fun _ _ _ => rfl,hb,rfl,old,rfl⟩
      simp [arena,pop]


/-- A sequence of control events, with each boundary related to its
first-order state. The two counters are instruction steps and indexed
subroutine transitions, respectively. Neither counter is machine data. -/
inductive Journey (w : ℕ) : Machine R → Bank → List Tag → ℕ → ℕ → Machine R → Bank → Prop where
  | nil {m : Machine R} {x : Bank} (h : Rep w x m) :
      Journey w m x [] 0 0 m x
  | cons {m z : Machine R} {x y b : Bank} {L : List Tag} {n e : ℕ}
      (hx : Rep w x m) (go : Segment w m x y (cycles m)) (pr : Protected x y)
      (tail : Journey w (tick m) y L n e z b) :
      Journey w m x (tag m :: L) (cycles m + n) (primitive m + e) z b

theorem lower {z : Machine R} {L : List Tag} (h : Trip m L n z)
    (hr : Fits w (6*F+K+1)) (hs : m.Safe F K) (hx : Rep w x m) :
    ∃ y, Journey w m x L (bill cycles L.length m) (bill primitive L.length m) z y ∧
      Rep w y z := by
  induction h generalizing x with
  | nil => exact ⟨_,.nil hx,hx⟩
  | cons h ih =>
    obtain ⟨d,go,pr,hd⟩ := advance hr hs hx
    obtain ⟨y,hy,rep⟩ := ih hs.advance hd
    exact ⟨_,.cons hx go pr hy,rep⟩

/-- Every event boundary has at most six live words per unit of root
fuel. Memory from that limit onwards retains its initial contents. -/
theorem Journey.boundary {z : Machine R} {L : List Tag} {e : ℕ}
    (h : Journey w m x L n e z y) (hs : m.Safe F K) (i : ℕ) (hi : i ≤ L.length) :
    ∃ d, Rep w d (tick^[i] m) ∧ d.sp ≤ 6*F ∧ ∀ j, 6*F ≤ j → d.mem j = x.mem j := by
  have extent {x : Bank} {m : Machine R} (rep : Rep w x m) (safe : m.Safe F K) :
      x.sp ≤ 6*F := by rw [rep.2.1]; exact Nat.mul_le_mul_left _ safe.height
  induction h generalizing i with
  | nil hx =>
    have he : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    exact ⟨_,hx,extent hx hs,fun _ _ => rfl⟩
  | @cons m z x d b L n e hx go pr tail ih =>
    cases i with
    | zero => exact ⟨_,hx,extent hx hs,fun _ _ => rfl⟩
    | succ i =>
      have hd : Rep w d (tick m) := by cases tail <;> assumption
      obtain ⟨r,rep,sp,mem⟩ := ih hs.advance i (Nat.le_of_succ_le_succ hi)
      rw [Function.iterate_succ_apply]
      exact ⟨r,rep,sp,fun j hj => (mem j hj).trans
        (pr j ((extent hx hs).trans hj) ((extent hd hs.advance).trans hj))⟩

def initial (t : Indexed.RecControl.Task R) (M : ℕ → ℕ) : Bank :=
  ⟨M,0,t.k,t.fuel,test t,0,0,0,0,0,0⟩

theorem initial_rep (t : Indexed.RecControl.Task R) (M : ℕ → ℕ)
    (hw : Fits w (6*t.fuel+t.k+1)) (hM : ∀ i, Fits w (M i)) :
    Rep w (initial t M) (start t) := by
  have h0 : Fits w 0 := hw.of_le (by omega)
  have h1 : Fits w 1 := hw.of_le (by omega)
  have hk : Fits w t.k := hw.of_le (by omega)
  have hf : Fits w t.fuel := hw.of_le (by omega)
  have he : Fits w (test t) := by
    unfold test
    cases t.d.vs.isEmpty
    · exact h0
    · exact h1
  refine ⟨⟨?_,hM⟩,rfl,trivial,rfl,rfl,rfl⟩
  intro i
  fin_cases i <;> first | exact h0 | exact h1 | exact hk | exact hf | exact he

private def reserve : Machine R → ℕ
  | .done _ => 0
  | _ => 1

private theorem event_bound (m : Machine R) :
    cycles m + reserve (tick m) ≤ 16*Indexed.RecControl.control m + reserve m := by
  cases m with
  | done => exact le_rfl
  | ret v s => cases s <;> simp [cycles,reserve,tick,resume,Indexed.RecControl.control]
  | enter t s =>
    simp only [cycles,Indexed.RecControl.control,Indexed.RecControl.Task.overhead,tick,branch,reserve]
    split
    · exact (by decide : 3+1 ≤ 16*1+1)
    split
    · exact (by decide : 4+1 ≤ 16*1+1)
    cases t.split.val
    · exact (by decide : 6+1 ≤ 16*2+1)
    · exact (by decide : 21+1 ≤ 16*3+1)

theorem total_bound (m : Machine R) (i : ℕ) :
    bill cycles i m ≤ 16*bill Indexed.RecControl.control i m + reserve m := by
  induction i generalizing m with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [bill,bill]
    have := ih (tick m)
    have := event_bound m
    omega

def instructions (t : Indexed.RecControl.Task R) := bill cycles (Indexed.RecControl.steps t) (start t) + 1
def external (t : Indexed.RecControl.Task R) := bill primitive (Indexed.RecControl.steps t) (start t)

theorem accounting (t : Indexed.RecControl.Task R) :
    instructions t + external t ≤ 16*t.search.time + 2 := by
  unfold instructions external
  rw [← exact_count]
  have h := total_bound (start t) (Indexed.RecControl.steps t)
  simp only [start,reserve] at h
  unfold start
  omega

/-- Start at the graph entry port. The last branch goes to a genuine
Word-RAM halt whose output is the existence bit of the indexed answer. -/
theorem controller (t : Indexed.RecControl.Task R) (M : ℕ → ℕ)
    (hw : Fits w (6*t.fuel+t.k+1)) (hM : ∀ i, Fits w (M i)) :
    ∃ y, Journey w (start t) (initial t M) (events t) (instructions t - 1)
        (external t) (.done t.search.val) y ∧
      y.data.Bounded w ∧ y.sp = 0 ∧
      step w program ⟨46,y.data⟩ = .halt (flag t.search.val) := by
  obtain ⟨y,go,hy⟩ := lower (trip t) hw (safe t 0) (initial_rep t M hw hM)
  refine ⟨y,go,hy.1,hy.2.1,?_⟩
  have hv : y.data.regs 6 = flag t.search.val := hy.2.2
  rw [step_halt (i := 6) (by rfl),hv]


theorem overhead (t : Indexed.RecControl.Task R) :
    instructions t + external t ≤ 18*t.search.time := by
  have h := accounting t
  have hp : 0 < t.search.time := by
    cases t.search <;> exact Nat.succ_pos _
  omega

section Root
variable [DecidableEq V] (d : Indexed.Data V) (hd : d.Valid) (k : ℕ)

def cost :=
  let t := root d hd k
  prelude d + instructions t + external t

theorem cost_le : cost d hd k ≤ 18*work d hd k := by
  have h := overhead (root d hd k)
  simp only [cost,work,exact_count]
  omega

theorem log_width (hk : k ≤ d.vs.length) :
    width (root d hd k).fuel k ≤ (d.vs.length+d.es.length+1).log2 + 5 := by
  rw [root_fuel,width]
  have hm : d.vs.length+d.es.length+1 <
      2^((d.vs.length+d.es.length+1).log2+1) :=
    (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  apply Nat.succ_le_of_lt
  apply (Nat.log2_lt (by omega)).mpr
  rw [show (d.vs.length+d.es.length+1).log2+5 =
      (d.vs.length+d.es.length+1).log2+1+4 by omega, pow_add]
  omega

variable [Fintype V]

/-- Correctness and total mixed cost with an arbitrary initial word memory.
The indexed prelude and port charges are included in the estimate. -/
theorem root_spec (M : ℕ → ℕ) (hM : ∀ i, Fits (width (root d hd k).fuel k) (M i)) :
    let t := root d hd k
    let w := width t.fuel k
    let v := (solve d hd k).1
    (∃ y, Journey w (start t) (initial t M) (events t) (instructions t-1) (external t)
        (.done v) y ∧ y.data.Bounded w ∧ y.sp = 0 ∧
        step w program ⟨46,y.data⟩ = .halt (flag v)) ∧
    Compression.Minimum d.rel k ⟨v.map Indexed.read,cost d hd k⟩ ∧
    cost d hd k ≤ 18*(2^(k*logStar k+263*(k+1))*d.vol) := by
  obtain ⟨hmin,ht,_⟩ := solve_spec d hd k
  refine ⟨?_,hmin,(cost_le d hd k).trans (Nat.mul_le_mul_left _ ht)⟩
  have hv : (solve d hd k).1 = (root d hd k).search.val := by rw [solve,drive_eq]
  rw [hv]
  exact controller _ _ (width_fit _ _) hM

/-- Clipping the input parameter also bounds the width when k is very
large. The external solver still returns a minimum set for the input k. -/
theorem clipped_spec (M : ℕ → ℕ)
    (hM : ∀ i, Fits (width (root d hd (min k d.vs.length)).fuel (min k d.vs.length)) (M i)) :
    let b := min k d.vs.length
    let t := root d hd b
    let w := width t.fuel b
    let v := (solve d hd b).1
    w ≤ (d.vs.length + d.es.length + 1).log2 + 5 ∧
    (∃ y, Journey w (start t) (initial t M) (events t) (instructions t-1) (external t)
        (.done v) y ∧ y.data.Bounded w ∧ y.sp = 0 ∧
        step w program ⟨46,y.data⟩ = .halt (flag v)) ∧
    Compression.Minimum d.rel k ⟨v.map Indexed.read,cost d hd b⟩ ∧
    cost d hd b ≤ 18*(2^(b*logStar b+263*(b+1))*d.vol) := by
  obtain ⟨go,⟨⟨yes,no⟩,best⟩,hc⟩ := root_spec d hd (min k d.vs.length) M hM
  refine ⟨log_width d hd _ (min_le_right _ _),go,⟨⟨?_,?_⟩,best⟩,hc⟩
  · intro X hv
    have h := yes X hv
    exact ⟨h.1.trans (min_le_left _ _),h.2⟩
  · intro hv X hX
    exact no hv X (le_min hX ((Finset.card_le_univ X).trans_eq hd.verts.length.symm))

end Root

end DFVS.Flat.Control
