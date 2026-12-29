import Frontier
import DFVS.RamRelax

/-!
# Fixed instructions for a depth-first DFVS search

The mask is its own recursion stack. Positive table entries are retained
vertices and zero entries are deletions. When a leaf fails, the machine
resets the positive ranks and unwinds until the next branch fits the budget.
The two endpoints of every arc are encoded as addresses, as in Flat.encode.
-/

namespace DFVS.Flat.Search
open Cslib.WordRAM Indexed.Relax

/-- Registers 0 through 12 hold zero, one, input length, cursor, two
temporaries, last vertex address, budget, current depth limit, unused
budget, rank ceiling, source address, and two. -/
def code : Program .standard 13 := [
  -- 0. Read the two header words and form (n+2)-2+(n+2).
  .op (.const 1 1), .op (.load 2 0), .op (.load 6 1), .op (.const 12 2),
  .op (.load 7 12), .op (.bin .sub 10 6 12), .op (.bin .add 10 10 6),
  -- 7. Fill the vertex table with ones.
  .op (.copy 3 12), .branch (.eq 3 6) 12, .op (.bin .add 3 3 1),
  .op (.store 3 1), .jump 8,
  -- 12. Try the current mask. Scan until the first offending arc.
  .op (.copy 3 6), .branch (.eq 3 2) 50,
  .op (.bin .add 3 3 1), .op (.load 11 3), .op (.load 4 11),
  .op (.bin .add 3 3 1), .op (.load 5 3), .op (.load 5 5),
  .branch (.eq 4 0) 13, .branch (.lt 5 4) 13,
  -- 22. Reject if the target is at the ceiling. Otherwise raise the source.
  .branch (.eq 5 10) 26, .op (.bin .add 5 5 1), .op (.store 11 5), .jump 12,
  -- 26. Reset the ranks without changing the mask.
  .op (.copy 3 12), .branch (.eq 3 6) 33, .op (.bin .add 3 3 1),
  .op (.load 4 3), .branch (.eq 4 0) 27, .op (.store 3 1), .jump 27,
  -- 33. Unwind. A positive entry can be changed to zero once.
  .op (.copy 3 12), .branch (.eq 3 6) 45, .op (.bin .add 3 3 1),
  .op (.load 4 3), .branch (.eq 4 0) 42, .branch (.eq 9 0) 34,
  .op (.store 3 0), .op (.bin .sub 9 9 1), .jump 12,
  -- 42. Restore a deleted vertex and return one unit of budget.
  .op (.store 3 1), .op (.bin .add 9 9 1), .jump 34,
  -- 45. Increase the limit or finish. The mask remains in cells 3 to n+2.
  .branch (.eq 8 7) 49, .op (.bin .add 8 8 1), .op (.copy 9 8),
  .jump 12, .halt 0, .halt 1]

theorem fixed : code.length = 51 ∧ code.IsRandFree ∧ ¬ code.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [code, Program.IsRandFree, Instr.IsRandFree, Program.ReadsWidth, Instr.ReadsWidth,
    Op.ReadsWidth, Op.bin]

abbrev Memory := ℕ → ℕ
abbrev Machine := State 13
abbrev Post := Machine → Prop

def regs (M : Memory) (o e i a b h k d r l u t : ℕ) : Data 13 :=
  ⟨![0,o,e,i,a,b,h,k,d,r,l,u,t], M⟩

/-- A path to a specified set of states, with an upper bound on its length. -/
def To (w pc : ℕ) (x : Data 13) (P : Post) (s : ℕ) : Prop :=
  ∃ y j, Runs w code ⟨pc,x⟩ y j ∧ j ≤ s ∧ P y

variable {w pc j s s' : ℕ} {P Q : Post} {x y : Data 13}

theorem To.stop (hp : P ⟨pc,x⟩) : To w pc x P s :=
  ⟨_,0,.refl _,Nat.zero_le _,hp⟩

theorem To.mono (hs : s ≤ s') (h : To w pc x P s) : To w pc x P s' := by
  obtain ⟨z,i,hi,he,hz⟩ := h
  exact ⟨z,i,hi,he.trans hs,hz⟩

theorem To.map (h : To w pc x P s) (f : ∀ z, P z → Q z) : To w pc x Q s := by
  obtain ⟨z,i,hi,he,hz⟩ := h
  exact ⟨z,i,hi,he,f _ hz⟩

theorem To.bind {b : ℕ} (h : To w pc x P s) (hs : s+b ≤ s')
    (f : ∀ z, P z → To w z.pc z.data Q b) : To w pc x Q s' := by
  obtain ⟨z,i,hi,he,hz⟩ := h
  obtain ⟨v,t,hv,ht,hq⟩ := f z hz
  exact ⟨v,i+t,hi.trans hv,by omega,hq⟩

theorem To.head (h : Next w code ⟨pc,x⟩ ⟨j,y⟩) (hr : To w j y P s) :
    To w pc x P (s+1) := by
  obtain ⟨z,i,hi,he,hz⟩ := hr
  exact ⟨z,i+1,hi.head _ _ _ _ h,Nat.succ_le_succ he,hz⟩

theorem yes {c : Cond 13} (hp : code[pc]? = some (.branch c j)) (hc : c.Holds x)
    (hr : To w j x P s) : To w pc x P (s+1) := by
  refine To.head ?_ hr
  unfold Next
  rw [step_branch (s := ⟨pc,x⟩) hp, if_pos hc]

theorem no {c : Cond 13} (hp : code[pc]? = some (.branch c j)) (hc : ¬c.Holds x)
    (hr : To w (pc+1) x P s) : To w pc x P (s+1) := by
  refine To.head ?_ hr
  unfold Next
  rw [step_branch (s := ⟨pc,x⟩) hp, if_neg hc]

theorem jump (hp : code[pc]? = some (.jump j)) (hr : To w j x P s) :
    To w pc x P (s+1) := To.head (step_jump (s := ⟨pc,x⟩) hp) hr

theorem op {o : Op .standard 13} (hp : code[pc]? = some (.op o)) (he : o.eval w x = some y)
    (hr : To w (pc+1) y P s) : To w pc x P (s+1) :=
  To.head (step_op (s := ⟨pc,x⟩) hp he) hr

variable {M : Memory} {o e i a b h k d r l u t v : ℕ}

-- Register effects, independent of the program counter.
macro "matchRegs" : tactic =>
  `(tactic| (
    refine Data.ext ?_ rfl
    funext ⟨j,hj⟩
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
    | _+13 => omega))

theorem inc (hp : code[pc]? = some (.op (.bin .add 3 3 1))) (hf : Fits w (i+o))
    (hr : To w (pc+1) (regs M o e (i+o) a b h k d r l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := by
  refine op hp ?_ hr
  change Data.put w (regs M o e i a b h k d r l u t) 3 (i+o) = _
  rw [Data.put_of_fits hf]
  apply congrArg some
  matchRegs

theorem loadA (hp : code[pc]? = some (.op (.load 4 3))) (hv : M i = v)
    (hr : To w (pc+1) (regs M o e i v b h k d r l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := by
  subst v
  refine op hp ?_ hr
  rw [Op.eval_load]
  apply congrArg some
  matchRegs

theorem loadU (hp : code[pc]? = some (.op (.load 11 3))) (hv : M i = v)
    (hr : To w (pc+1) (regs M o e i a b h k d r l v t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := by
  subst v
  refine op hp ?_ hr
  rw [Op.eval_load]
  apply congrArg some
  matchRegs

theorem source (hp : code[pc]? = some (.op (.load 4 11))) (hv : M u = v)
    (hr : To w (pc+1) (regs M o e i v b h k d r l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := by
  subst v
  refine op hp ?_ hr
  rw [Op.eval_load]
  apply congrArg some
  matchRegs

theorem target (hp : code[pc]? = some (.op (.load 5 3))) (hv : M i = v)
    (hr : To w (pc+1) (regs M o e i a v h k d r l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := by
  subst v
  refine op hp ?_ hr
  rw [Op.eval_load]
  apply congrArg some
  matchRegs

theorem loadB (hp : code[pc]? = some (.op (.load 5 5))) (hv : M b = v)
    (hr : To w (pc+1) (regs M o e i a v h k d r l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := by
  subst v
  refine op hp ?_ hr
  rw [Op.eval_load]
  apply congrArg some
  matchRegs

theorem first (hp : code[pc]? = some (.op (.copy 3 12)))
    (hr : To w (pc+1) (regs M o e t a b h k d r l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := by
  refine op hp ?_ hr
  rw [Op.eval_copy]
  apply congrArg some
  matchRegs

theorem beginScan (hp : code[pc]? = some (.op (.copy 3 6)))
    (hr : To w (pc+1) (regs M o e h a b h k d r l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := by
  refine op hp ?_ hr
  rw [Op.eval_copy]
  apply congrArg some
  matchRegs

theorem raiseB (hp : code[pc]? = some (.op (.bin .add 5 5 1))) (hf : Fits w (b+o))
    (hr : To w (pc+1) (regs M o e i a (b+o) h k d r l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := by
  refine op hp ?_ hr
  change Data.put w (regs M o e i a b h k d r l u t) 5 (b+o) = _
  rw [Data.put_of_fits hf]
  apply congrArg some
  matchRegs

theorem takeOne (hp : code[pc]? = some (.op (.bin .sub 9 9 1))) (hf : Fits w (r-o))
    (hr : To w (pc+1) (regs M o e i a b h k d (r-o) l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := by
  refine op hp ?_ hr
  change Data.put w (regs M o e i a b h k d r l u t) 9 (r-o) = _
  rw [Data.put_of_fits hf]
  apply congrArg some
  matchRegs

theorem giveOne (hp : code[pc]? = some (.op (.bin .add 9 9 1))) (hf : Fits w (r+o))
    (hr : To w (pc+1) (regs M o e i a b h k d (r+o) l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := by
  refine op hp ?_ hr
  change Data.put w (regs M o e i a b h k d r l u t) 9 (r+o) = _
  rw [Data.put_of_fits hf]
  apply congrArg some
  matchRegs

theorem nextLimit (hp : code[pc]? = some (.op (.bin .add 8 8 1))) (hf : Fits w (d+o))
    (hr : To w (pc+1) (regs M o e i a b h k (d+o) r l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := by
  refine op hp ?_ hr
  change Data.put w (regs M o e i a b h k d r l u t) 8 (d+o) = _
  rw [Data.put_of_fits hf]
  apply congrArg some
  matchRegs

theorem resetLimit (hp : code[pc]? = some (.op (.copy 9 8)))
    (hr : To w (pc+1) (regs M o e i a b h k d d l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := by
  refine op hp ?_ hr
  rw [Op.eval_copy]
  apply congrArg some
  matchRegs

theorem putOne (hp : code[pc]? = some (.op (.store 3 1)))
    (hr : To w (pc+1) (regs (Function.update M i o) o e i a b h k d r l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := op hp rfl hr

theorem putZero (hp : code[pc]? = some (.op (.store 3 0)))
    (hr : To w (pc+1) (regs (Function.update M i 0) o e i a b h k d r l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := op hp rfl hr

theorem putRank (hp : code[pc]? = some (.op (.store 11 5)))
    (hr : To w (pc+1) (regs (Function.update M u b) o e i a b h k d r l u t) P s) :
    To w pc (regs M o e i a b h k d r l u t) P (s+1) := op hp rfl hr

variable {n : ℕ} {es : List (Fin n × Fin n)} {c : Fin n → ℕ}

abbrev bank (M : Memory) (n m k d r i a b u : ℕ) :=
  regs M 1 (n+2+2*m) i a b (n+2) k d r (2*n+2) u 2

structure Bounds (w n m : ℕ) : Prop where
  last : Fits w (n+2+2*m)
  ceiling : Fits w (2*n+2)

structure Layout (M : Memory) (es : List (Fin n × Fin n)) (c : Fin n → ℕ) : Prop where
  get : ∀ v, M (v.val+3) = c v
  arcs : Segment M (n+2) (endpoints es)

theorem Layout.set (hm : Layout M es c) (v : Fin n) (z : ℕ) :
    Layout (Function.update M (v.val+3) z) es (Function.update c v z) := by
  constructor
  · intro j
    by_cases hj : j = v
    · subst j; simp
    have he : j.val+3 ≠ v.val+3 := fun h => hj (Fin.ext (by omega))
    simp only [Function.update_of_ne he,Function.update_of_ne hj,hm.get]
  · exact Cslib.WordRAM.Block.HoldsList.frame hm.arcs fun j hj _ =>
      Function.update_of_ne (by omega) _ _

/-- A full table of labels. The next instruction starts the first arc. -/
def Ready (es : List (Fin n × Fin n)) (k d r : ℕ) (X : Finset (Fin n)) : Post :=
  fun z => ∃ M i a b u, Layout M es (labels X) ∧
    z = ⟨12,bank M n es.length k d r i a b u⟩

/-- After exhausting a subtree the cursor points immediately below the
next vertex to try. The subtree has restored all its own cells. -/
def Back (es : List (Fin n × Fin n)) (k d r i : ℕ) (X : Finset (Fin n)) : Post :=
  fun z => ∃ M a b u, Layout M es (labels X) ∧
    z = ⟨34,bank M n es.length k d r (i+2) a b u⟩

end DFVS.Flat.Search
