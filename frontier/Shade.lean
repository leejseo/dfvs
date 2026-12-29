import WalkState

/-! # Coloring a split in reverse order and reading one class -/
namespace DFVS.Flat.Shade
open Cslib.WordRAM
open Induce (Mem)

def program : Program .standard 14 := [
  -- Start at the end of the vertex list. Only a set bit advances the rank.
  .branch (.eq 2 7) 16, .op (.bin .sub 2 2 1), .op (.bin .sub 2 2 1),
  .op (.load 4 2), .op (.bin .add 5 4 9), .op (.load 6 4),
  .branch (.eq 6 0) 14, .branch (.lt 3 10) 10, .op (.copy 6 0), .jump 13,
  .op (.bin .add 6 3 12), .op (.load 6 6), .op (.bin .add 6 6 11),
  .op (.bin .add 3 3 1), .op (.store 5 6), .jump 0, .halt 0,
  -- Start at the beginning. Compare with the requested positive label.
  .branch (.eq 2 8) 30, .op (.load 4 2), .op (.bin .add 5 4 9), .op (.load 5 5),
  .op (.bin .add 4 4 13), .branch (.eq 5 11) 25, .op (.copy 6 0), .jump 26,
  .op (.copy 6 1), .op (.store 4 6), .op (.bin .add 2 2 1), .op (.bin .add 2 2 1),
  .jump 17, .halt 0,
  -- Store one digit supplied by the ticket decoder.
  .op (.store 2 3), .halt 0]

theorem fixed : program.length = 33 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Config where
  q : ℕ
  stop : ℕ
  base : ℕ
  s : ℕ
  label : ℕ

structure Bank where
  mem : Mem
  i : ℕ
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

def Bank.data (b : Bank) (a : Config) : Data 14 :=
  ⟨![0,1,b.i,b.k,b.x,b.y,b.z,8*a.q,a.stop,a.base,a.s,a.label,a.q,22*a.q],b.mem⟩

def atPC (a : Config) (pc : ℕ) (b : Bank) : State 14 := ⟨pc,b.data a⟩

abbrev Run (w : ℕ) (a : Config) (pc : ℕ) (b : Bank) (p : ℕ) (z : Bank) (t : ℕ) :=
  Runs w program (atPC a pc b) (atPC a p z) t

def Bank.put (b : Bank) (r : Fin 14) (v : ℕ) :=
  match r.val with
  | 2 => {b with i := v}
  | 3 => {b with k := v}
  | 4 => {b with x := v}
  | 5 => {b with y := v}
  | 6 => {b with z := v}
  | _ => b

def dest (r : Fin 14) := 2 ≤ r.val ∧ r.val ≤ 6

instance (r : Fin 14) : Decidable (dest r) := by unfold dest; infer_instance

theorem Bank.set (z : Bank) (a : Config) (r : Fin 14) (v : ℕ) (h : dest r) :
    (z.data a).set r v = (z.put r v).data a := by
  apply Data.ext
  · funext s
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) h) | (fin_cases s <;> rfl)
  · fin_cases r <;> rfl

variable {a : Config} {b z : Bank} {w pc p t : ℕ}

theorem load (r s : Fin 14) (v : ℕ) (hp : program[pc]? = some (.op (.load r s)))
    (hr : dest r) (hv : b.mem ((b.data a).regs s) = v)
    (go : Run w a (pc+1) (b.put r v) p z t) : Run w a pc b p z (t+1) := by
  refine go.head _ _ _ _ (step_op (s := atPC a pc b) hp ?_)
  change Op.eval _ _ (b.data a) = _
  rw [Op.eval_load,Bank.set _ _ _ _ hr,← hv]
  rfl

theorem copy (r s : Fin 14) (v : ℕ) (hp : program[pc]? = some (.op (.copy r s)))
    (hr : dest r) (hv : (b.data a).regs s = v)
    (go : Run w a (pc+1) (b.put r v) p z t) : Run w a pc b p z (t+1) := by
  refine go.head _ _ _ _ (step_op (s := atPC a pc b) hp ?_)
  change Op.eval _ _ (b.data a) = _
  rw [Op.eval_copy,Bank.set _ _ _ _ hr,hv]

theorem alu (o : BinOp) (r s l : Fin 14) (v : ℕ)
    (hp : program[pc]? = some (.op (.bin o r s l))) (hr : dest r)
    (hv : o.eval ((b.data a).regs s) ((b.data a).regs l) = v) (hf : Fits w v)
    (go : Run w a (pc+1) (b.put r v) p z t) : Run w a pc b p z (t+1) := by
  refine go.head _ _ _ _ (step_op (s := atPC a pc b) hp ?_)
  change Op.eval _ _ (b.data a) = _
  rw [Op.eval_bin,hv,Data.put_of_fits hf,Bank.set _ _ _ _ hr]

theorem save (r s : Fin 14) (v i : ℕ) (hp : program[pc]? = some (.op (.store r s)))
    (hi : (b.data a).regs r = i) (hv : (b.data a).regs s = v)
    (go : Run w a (pc+1) {b with mem := Function.update b.mem i v} p z t) :
    Run w a pc b p z (t+1) := by
  subst i v
  exact go.head _ _ _ _ (step_op (s := atPC a pc b) hp rfl)

theorem jump (i : ℕ) (hp : program[pc]? = some (.jump i))
    (go : Run w a i b p z t) : Run w a pc b p z (t+1) :=
  go.head _ _ _ _ (step_jump (s := atPC a pc b) hp)

theorem yes (c : Cond 14) (i : ℕ) (hp : program[pc]? = some (.branch c i))
    (h : c.Holds (b.data a)) (go : Run w a i b p z t) : Run w a pc b p z (t+1) := by
  refine go.head _ _ _ _ ?_
  unfold Next atPC
  rw [step_branch hp,if_pos h]

theorem no (c : Cond 14) (i : ℕ) (hp : program[pc]? = some (.branch c i))
    (h : ¬c.Holds (b.data a)) (go : Run w a (pc+1) b p z t) : Run w a pc b p z (t+1) := by
  refine go.head _ _ _ _ ?_
  unfold Next atPC
  rw [step_branch hp,if_neg h]

end DFVS.Flat.Shade
