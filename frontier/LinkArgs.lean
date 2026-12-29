import LinkRun

/-!
# Straight-line register assignments in a fixed calling sequence

An assignment reads the current register file (and optionally a memory
cell). Evaluation is sequential. In particular a register returned by
one worker may be read explicitly by the next setup. The compiler emits
a single standard instruction for each assignment.
-/
namespace DFVS.Flat.Link
open Cslib.WordRAM

variable {R w pc : ℕ} {Q A B : Program .standard R} {y : Data R}

/-- A literal fragment of a larger program at the given program counter. -/
def At (Q : Program .standard R) (pc : ℕ) (A : Program .standard R) :=
  ∀ ⦃i op⦄, A[i]? = some op → Q[pc+i]? = some op

theorem At.whole (Q : Program .standard R) : At Q 0 Q := by
  intro i op h
  simpa only [Nat.zero_add] using h

theorem At.left (h : At Q pc (A ++ B)) : At Q pc A := by
  intro i op he
  apply h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).choose,he]

theorem At.right (h : At Q pc (A ++ B)) : At Q (pc+A.length) B := by
  intro i op he
  rw [Nat.add_assoc]
  apply h
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,he]

theorem At.cons {op : Instr .standard R} (h : At Q pc (op :: A)) :
    Q[pc]? = some op ∧ At Q (pc+1) A := by
  have h' : At Q pc ([op] ++ A) := h
  exact ⟨h' (i := 0) rfl,h'.right⟩

theorem At.single {op : Instr .standard R} (h : At Q pc [op]) : Q[pc]? = some op :=
  h.cons.1

theorem At.linked {r k : ℕ} {L : Layout r R} {P : Program .standard r}
    (h : At Q pc (compile L pc k P)) : Linked L pc k P Q := by
  intro i op he
  obtain ⟨u,v⟩ := fetch L pc k he
  exact ⟨h u,by rw [loc,Nat.add_assoc]; exact h v⟩

inductive Arg (R : ℕ) where
  | const (d : Fin R) (v : ℕ)
  | copy (d src : Fin R)
  | bin (f : BinOp) (d i j : Fin R)
  | load (d addr : Fin R)

namespace Arg

def dest : Arg R → Fin R
  | .const d _ | .copy d _ | .bin _ d _ _ | .load d _ => d

def value (y : Data R) : Arg R → ℕ
  | .const _ v => v
  | .copy _ i => y.regs i
  | .bin f _ i j => f.eval (y.regs i) (y.regs j)
  | .load _ i => y.mem (y.regs i)

def op : Arg R → Op .standard R
  | .const d v => .const d v
  | .copy d i => .copy d i
  | .bin f d i j => .bin f d i j
  | .load d a => .load d a

def assign (y : Data R) (a : Arg R) := y.set a.dest (a.value y)

/-- The only possible failures are overflowing a constant or a binary
operation. Copy and load read bounded values in bounded configurations. -/
def safe (w : ℕ) (y : Data R) (a : Arg R) : Prop :=
  match a with
  | .const _ _ | .bin _ _ _ _ => Fits w (a.value y)
  | .copy _ _ | .load _ _ => True

theorem eval_op {a : Arg R} (h : safe w y a) : a.op.eval w y = some (assign y a) := by
  cases a with
  | const | bin => exact Data.put_of_fits h
  | copy | load => rfl

def eval (y : Data R) : List (Arg R) → Data R
  | [] => y
  | a :: l => eval (assign y a) l

def Safe (w : ℕ) (y : Data R) : List (Arg R) → Prop
  | [] => True
  | a :: l => safe w y a ∧ Safe w (assign y a) l

def code (l : List (Arg R)) : Program .standard R := l.map (fun a => .op a.op)

@[simp] theorem length (l : List (Arg R)) : (code l).length = l.length := List.length_map _

theorem fixed (l : List (Arg R)) : (code l).IsRandFree ∧ ¬(code l).ReadsWidth := by
  constructor
  · intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    trivial
  rintro ⟨i,hi,h⟩
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
  cases a <;> simp [op,Instr.ReadsWidth,Op.ReadsWidth,Op.bin] at h

@[simp] theorem mem (y : Data R) (l : List (Arg R)) : (eval y l).mem = y.mem := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih => exact ih (assign y a)

theorem away (y : Data R) (l : List (Arg R)) (i : Fin R) (h : ∀ a ∈ l, i ≠ a.dest) :
    (eval y l).regs i = y.regs i := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    rw [eval,ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    exact Function.update_of_ne (h a (List.mem_cons_self ..)) _ _

theorem run {l : List (Arg R)} (atPC : At Q pc (code l)) (ok : Safe w y l) :
    Runs w Q ⟨pc,y⟩ ⟨pc+l.length,eval y l⟩ l.length := by
  induction l generalizing pc y with
  | nil => exact .refl _
  | cons a l ih =>
    change At Q pc (.op a.op :: code l) at atPC
    obtain ⟨hp,ht⟩ := atPC.cons
    rw [List.length_cons,show pc+(l.length+1) = pc+1+l.length by omega]
    exact (ih ht ok.2).head _ _ _ _ (step_op (s := ⟨pc,y⟩) hp (eval_op ok.1))

end Arg
end DFVS.Flat.Link
