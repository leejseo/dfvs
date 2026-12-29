import Slots

/-!
# Fixed instructions for a clocked depth-first search

Root lists and the output are diagonal pairs. The stack grows upwards
in pairs (vertex, next pointer), and the output grows downwards. Each
nonzero row pointer addresses a pair (destination, next pointer).
The label bank uses zero for unseen and a positive root serial otherwise.
-/
namespace DFVS.Flat.SccStep
open Cslib.WordRAM
open Induce (Mem)

/-- Registers 0,1,2 hold constants. Registers 3 through 11 hold the
clock, row and label bases, stack base and pointer, root cursor and
end, output cursor and root serial. Registers 12,13,14 are scratch. -/
def program : Program .standard 15 := [
  -- 0. Stop on fuel exhaustion. Otherwise begin one tick.
  .branch (.eq 3 0) 34, .op (.bin .sub 3 3 1), .branch (.eq 7 6) 18,
  -- 3. Read the row pointer from the current frame.
  .op (.bin .sub 13 7 1), .op (.load 14 13), .branch (.eq 14 0) 11,
  -- 6. Read one edge. Replace the row pointer by its successor.
  .op (.load 12 14), .op (.bin .add 14 14 1), .op (.load 14 14),
  .op (.store 13 14), .jump 22,
  -- 11. Finish a vertex, placing two copies at the front of the output.
  .op (.bin .sub 7 7 2), .op (.load 12 7), .op (.bin .sub 10 10 2),
  .op (.store 10 12), .op (.bin .add 13 10 1), .op (.store 13 12), .jump 0,
  -- 18. The stack is empty. Idle or start the next root.
  .branch (.eq 8 9) 0, .op (.load 12 8), .op (.bin .add 8 8 2),
  .op (.bin .add 11 11 1),
  -- 22. Check the label of the candidate. Return immediately if seen.
  .op (.bin .add 13 5 12), .op (.load 14 13), .branch (.eq 14 0) 26, .jump 0,
  -- 26. Read the new row head, mark the vertex and push a frame.
  .op (.bin .add 14 4 12), .op (.load 14 14), .op (.store 13 11),
  .op (.store 7 12), .op (.bin .add 7 7 1), .op (.store 7 14),
  .op (.bin .add 7 7 1), .jump 0,
  .halt 10]

theorem fixed : program.length = 35 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  fuel : ℕ
  head : ℕ
  label : ℕ
  stack : ℕ
  sp : ℕ
  root : ℕ
  endRoot : ℕ
  out : ℕ
  num : ℕ

def Bank.data (b : Bank) (x y z : ℕ) : Data 15 :=
  ⟨![0,1,2,b.fuel,b.head,b.label,b.stack,b.sp,b.root,b.endRoot,b.out,b.num,x,y,z],b.mem⟩

def atPC (pc : ℕ) (b : Bank) (x y z : ℕ) : State 15 := ⟨pc,b.data x y z⟩

def Bank.dec (b : Bank) : Bank := {b with fuel := b.fuel-1}

def Bank.nextRoot (b : Bank) : Bank := {b.dec with root := b.root+2, num := b.num+1}

def Bank.nextArc (b : Bank) (P : ℕ) : Bank :=
  {b.dec with mem := Function.update b.mem (b.sp-1) (b.mem (P+1))}

def Bank.push (b : Bank) (x : ℕ) : Bank :=
  {b with
    mem := Function.update (Function.update (Function.update b.mem (b.label+x) b.num) b.sp x)
      (b.sp+1) (b.mem (b.head+x))
    sp := b.sp+2}

def Bank.pop (b : Bank) : Bank :=
  let v := b.mem (b.sp-2)
  {b.dec with
    mem := Function.update (Function.update b.mem (b.out-2) v) (b.out-2+1) v
    sp := b.sp-2
    out := b.out-2}

/-- The caller may carry the previous scratch values into the next tick. -/
def Tick (w : ℕ) (b c : Bank) : Prop :=
  ∀ x y z, ∃ x' y' z' t, t ≤ 22 ∧
    Runs w program (atPC 0 b x y z) (atPC 0 c x' y' z') t

variable {w i l : ℕ} {X Y : Data 15} {dst : State 15}

private theorem load {d : Data 15} (r a : Fin 15) (v : ℕ)
    (h : program[i]? = some (.op (.load r a))) (hv : d.mem (d.regs a) = v)
    (g : Runs w program ⟨i+1,d.set r v⟩ dst l) : Runs w program ⟨i,d⟩ dst (l+1) := by
  subst v
  exact g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h rfl)

private theorem calcWord {d : Data 15} (op : BinOp) (r a b : Fin 15) (v : ℕ)
    (h : program[i]? = some (.op (.bin op r a b)))
    (hv : op.eval (d.regs a) (d.regs b) = v) (fit : Fits w v)
    (g : Runs w program ⟨i+1,d.set r v⟩ dst l) : Runs w program ⟨i,d⟩ dst (l+1) := by
  subst v
  exact g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h (Data.put_of_fits fit))

private theorem store (r u : Fin 15) (h : program[i]? = some (.op (.store r u)))
    (g : Runs w program ⟨i+1,X.write (X.regs r) (X.regs u)⟩ dst l) :
    Runs w program ⟨i,X⟩ dst (l+1) :=
  g.head _ _ _ _ (step_op (s := ⟨i,X⟩) h rfl)

private theorem skip (u v : Fin 15) (j : ℕ) (h : program[i]? = some (.branch (.eq u v) j))
    (hne : X.regs u ≠ X.regs v) (g : Runs w program ⟨i+1,X⟩ dst l) :
    Runs w program ⟨i,X⟩ dst (l+1) := by
  refine g.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨i,X⟩) h,if_neg (show ¬(Cond.eq u v).Holds X from hne)]

private theorem test (u v : Fin 15) (j : ℕ) (h : program[i]? = some (.branch (.eq u v) j))
    (heq : X.regs u = X.regs v) (g : Runs w program ⟨j,X⟩ dst l) :
    Runs w program ⟨i,X⟩ dst (l+1) := by
  refine g.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨i,X⟩) h,if_pos (show (Cond.eq u v).Holds X from heq)]

private theorem jump (j : ℕ) (h : program[i]? = some (.jump j))
    (g : Runs w program ⟨j,X⟩ dst l) : Runs w program ⟨i,X⟩ dst (l+1) :=
  g.head _ _ _ _ (step_jump (s := ⟨i,X⟩) h)

private theorem last (h : ∀ z, X.regs z = Y.regs z) (hm : X.mem = Y.mem) :
    Runs w program ⟨i,X⟩ ⟨i,Y⟩ 0 := by
  rw [Data.ext (funext h) hm]
  exact .refl _

variable {b : Bank} {x y z P : ℕ}

theorem stop (hf : b.fuel = 0) (x y z : ℕ) :
    Next w program (atPC 0 b x y z) (atPC 34 b x y z) := by
  unfold Next
  rw [step_branch (c := .eq 3 0) (t := 34) rfl,if_pos
    (show (Cond.eq 3 0).Holds (atPC 0 b x y z).data from hf)]
  rfl

theorem done (b : Bank) (x y z : ℕ) :
    step w program (atPC 34 b x y z) = .halt b.out :=
  step_halt (s := atPC 34 b x y z) (i := 10) rfl

theorem halt (hf : b.fuel = 0) (x y z : ℕ) :
    run w program 2 (atPC 0 b x y z) = some (b.out,2) :=
  (Executes.head (stop hf x y z) (Executes.halt (done b x y z))).run_eq

private theorem start (hf : b.fuel ≠ 0) (wf : Fits w b.fuel) (x y z : ℕ) :
    Runs w program (atPC 0 b x y z) (atPC 2 b.dec x y z) 2 := by
  refine skip 3 0 34 rfl hf ?_
  refine calcWord .sub 3 3 1 (b.fuel-1) rfl rfl (wf.of_le (Nat.sub_le _ _)) ?_
  refine last ?_ rfl
  intro r
  fin_cases r <;> rfl

theorem idle (hf : b.fuel ≠ 0) (wf : Fits w b.fuel)
    (hs : b.sp = b.stack) (hr : b.root = b.endRoot) : Tick w b b.dec := by
  intro x y z
  refine ⟨x,y,z,4,by decide,(start hf wf x y z).trans (m := 2) ?_⟩
  refine test 7 6 18 rfl hs ?_
  exact test 8 9 0 rfl hr (.refl _)

theorem pop (hf : b.fuel ≠ 0) (wf : Fits w b.fuel)
    (hs : b.sp ≠ b.stack) (hp : b.mem (b.sp-1) = 0)
    (ws : Fits w b.sp) (wo : Fits w b.out) (one : Fits w 1) : Tick w b b.pop := by
  intro x y z
  refine ⟨b.mem (b.sp-2),b.out-2+1,0,13,by decide,(start hf wf x y z).trans (m := 11) ?_⟩
  refine skip 7 6 18 rfl hs ?_
  refine calcWord .sub 13 7 1 (b.sp-1) rfl rfl (ws.of_le (Nat.sub_le _ _)) ?_
  refine load 14 13 0 rfl hp ?_
  refine test 14 0 11 rfl rfl ?_
  refine calcWord .sub 7 7 2 (b.sp-2) rfl rfl (ws.of_le (Nat.sub_le _ _)) ?_
  refine load 12 7 (b.mem (b.sp-2)) rfl rfl ?_
  refine calcWord .sub 10 10 2 (b.out-2) rfl rfl (wo.of_le (Nat.sub_le _ _)) ?_
  refine store 10 12 rfl ?_
  have h : Fits w (b.out-2+1) := by
    by_cases hh : b.out ≤ 1
    · exact one.of_le (by omega)
    exact wo.of_le (by omega)
  refine calcWord .add 13 10 1 (b.out-2+1) rfl rfl h ?_
  refine store 13 12 rfl ?_
  refine jump 0 rfl ?_
  refine last ?_ rfl
  intro r
  fin_cases r <;> rfl

private theorem root (hf : b.fuel ≠ 0) (wf : Fits w b.fuel) (hs : b.sp = b.stack)
    (hr : b.root ≠ b.endRoot) (hx : b.mem b.root = x)
    (wr : Fits w (b.root+2)) (wn : Fits w (b.num+1)) (a y z : ℕ) :
    Runs w program (atPC 0 b a y z) (atPC 22 b.nextRoot x y z) 7 := by
  refine (start hf wf a y z).trans (m := 5) ?_
  refine test 7 6 18 rfl hs ?_
  refine skip 8 9 0 rfl hr ?_
  refine load 12 8 x rfl hx ?_
  refine calcWord .add 8 8 2 (b.root+2) rfl rfl wr ?_
  refine calcWord .add 11 11 1 (b.num+1) rfl rfl wn ?_
  refine last ?_ rfl
  intro r
  fin_cases r <;> rfl

private theorem arc (hf : b.fuel ≠ 0) (wf : Fits w b.fuel) (hs : b.sp ≠ b.stack)
    (hp : b.mem (b.sp-1) = P) (hn : P ≠ 0) (hx : b.mem P = x)
    (ws : Fits w b.sp) (wp : Fits w (P+1)) (a y z : ℕ) :
    Runs w program (atPC 0 b a y z)
      (atPC 22 (b.nextArc P) x (b.sp-1) (b.mem (P+1))) 11 := by
  refine (start hf wf a y z).trans (m := 9) ?_
  refine skip 7 6 18 rfl hs ?_
  refine calcWord .sub 13 7 1 (b.sp-1) rfl rfl (ws.of_le (Nat.sub_le _ _)) ?_
  refine load 14 13 P rfl hp ?_
  refine skip 14 0 11 rfl hn ?_
  refine load 12 14 x rfl hx ?_
  refine calcWord .add 14 14 1 (P+1) rfl rfl wp ?_
  refine load 14 14 (b.mem (P+1)) rfl rfl ?_
  refine store 13 14 rfl ?_
  refine jump 22 rfl ?_
  refine last ?_ rfl
  intro r
  fin_cases r <;> rfl

private theorem seen (hm : b.mem (b.label+x) ≠ 0) (wl : Fits w (b.label+x)) :
    Runs w program (atPC 22 b x y z) (atPC 0 b x (b.label+x) (b.mem (b.label+x))) 4 := by
  refine calcWord .add 13 5 12 (b.label+x) rfl rfl wl ?_
  refine load 14 13 (b.mem (b.label+x)) rfl rfl ?_
  refine skip 14 0 26 rfl hm ?_
  refine jump 0 rfl ?_
  refine last ?_ rfl
  intro r
  fin_cases r <;> rfl

private theorem fresh (hm : b.mem (b.label+x) = 0) (wl : Fits w (b.label+x))
    (wh : Fits w (b.head+x)) (ws : Fits w (b.sp+2)) :
    Runs w program (atPC 22 b x y z)
      (atPC 0 (b.push x) x (b.label+x) (b.mem (b.head+x))) 11 := by
  refine calcWord .add 13 5 12 (b.label+x) rfl rfl wl ?_
  refine load 14 13 0 rfl hm ?_
  refine test 14 0 26 rfl rfl ?_
  refine calcWord .add 14 4 12 (b.head+x) rfl rfl wh ?_
  refine load 14 14 (b.mem (b.head+x)) rfl rfl ?_
  refine store 13 11 rfl ?_
  refine store 7 12 rfl ?_
  refine calcWord .add 7 7 1 (b.sp+1) rfl rfl (ws.of_le (by omega)) ?_
  refine store 7 14 rfl ?_
  refine calcWord .add 7 7 1 (b.sp+2) rfl rfl ws ?_
  refine jump 0 rfl ?_
  refine last ?_ rfl
  intro r
  fin_cases r <;> rfl

theorem rootSeen (hf : b.fuel ≠ 0) (wf : Fits w b.fuel) (hs : b.sp = b.stack)
    (hr : b.root ≠ b.endRoot) (hx : b.mem b.root = x)
    (wr : Fits w (b.root+2)) (wn : Fits w (b.num+1))
    (hm : b.mem (b.label+x) ≠ 0) (wl : Fits w (b.label+x)) :
    Tick w b b.nextRoot := by
  intro a y z
  exact ⟨_,_,_,11,by decide,(root hf wf hs hr hx wr wn a y z).trans
    (seen (b := b.nextRoot) (x := x) hm wl)⟩

theorem rootFresh (hf : b.fuel ≠ 0) (wf : Fits w b.fuel) (hs : b.sp = b.stack)
    (hr : b.root ≠ b.endRoot) (hx : b.mem b.root = x)
    (wr : Fits w (b.root+2)) (wn : Fits w (b.num+1))
    (hm : b.mem (b.label+x) = 0) (wl : Fits w (b.label+x))
    (wh : Fits w (b.head+x)) (ws : Fits w (b.sp+2)) :
    Tick w b (b.nextRoot.push x) := by
  intro a y z
  exact ⟨_,_,_,18,by decide,(root hf wf hs hr hx wr wn a y z).trans
    (fresh (b := b.nextRoot) (x := x) hm wl wh ws)⟩

theorem arcSeen (hf : b.fuel ≠ 0) (wf : Fits w b.fuel) (hs : b.sp ≠ b.stack)
    (hp : b.mem (b.sp-1) = P) (hn : P ≠ 0) (hx : b.mem P = x)
    (ws : Fits w b.sp) (wp : Fits w (P+1))
    (hm : (b.nextArc P).mem (b.label+x) ≠ 0) (wl : Fits w (b.label+x)) :
    Tick w b (b.nextArc P) := by
  intro a y z
  exact ⟨_,_,_,15,by decide,(arc hf wf hs hp hn hx ws wp a y z).trans
    (seen (b := b.nextArc P) (x := x) hm wl)⟩

theorem arcFresh (hf : b.fuel ≠ 0) (wf : Fits w b.fuel) (hs : b.sp ≠ b.stack)
    (hp : b.mem (b.sp-1) = P) (hn : P ≠ 0) (hx : b.mem P = x)
    (ws : Fits w b.sp) (wp : Fits w (P+1))
    (hm : (b.nextArc P).mem (b.label+x) = 0) (wl : Fits w (b.label+x))
    (wh : Fits w (b.head+x)) (ws' : Fits w (b.sp+2)) :
    Tick w b ((b.nextArc P).push x) := by
  intro a y z
  exact ⟨_,_,_,22,by decide,(arc hf wf hs hp hn hx ws wp a y z).trans
    (fresh (b := b.nextArc P) (x := x) hm wl wh ws')⟩

theorem Bank.bounded (hm : Slots.Words w b.mem) (hc : Fits w 2)
    (wf : Fits w b.fuel) (wh : Fits w b.head) (wl : Fits w b.label)
    (ws : Fits w b.stack) (wp : Fits w b.sp) (wr : Fits w b.root)
    (we : Fits w b.endRoot) (wo : Fits w b.out) (wn : Fits w b.num)
    (wx : Fits w x) (wy : Fits w y) (wz : Fits w z) : (b.data x y z).Bounded w := by
  refine ⟨?_,hm⟩
  have one := hc.of_le (show 1 ≤ 2 by decide)
  intro r
  fin_cases r
  · exact fits_zero w
  · exact one
  · exact hc
  · exact wf
  · exact wh
  · exact wl
  · exact ws
  · exact wp
  · exact wr
  · exact we
  · exact wo
  · exact wn
  · exact wx
  · exact wy
  · exact wz

theorem Tick.words {c : Bank} (h : Tick w b c) (hb : (b.data x y z).Bounded w) :
    Slots.Words w c.mem := by
  obtain ⟨_,_,_,_,_,r⟩ := h x y z
  exact (r.bounded hb).2

end DFVS.Flat.SccStep
