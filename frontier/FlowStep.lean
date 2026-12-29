import Slots

/-!
# One fixed program for the capped flow search and augmentation

The program starts with the row heads and darts already in memory. It
never reads a clock or calls a port. Clearing scans diagonal pairs. The
same stack area holds pending row pointers during search, then dart
pointers during path reconstruction and augmentation.
-/
namespace DFVS.Flat.FlowStep
open Cslib.WordRAM
open Induce (Mem)
open Function (update)

abbrev clearPC := 0
abbrev scanPC := 13
abbrev backPC := 51
abbrev sendPC := 61
def haltPC (ok : Bool) := if ok then 77 else 78

/-- Registers 0 through 5 contain the six offsets. Registers 6 through
16 are persistent. The remaining five may be arbitrary between ticks. -/
def program : Program .standard 22 := [
  -- 0. Clear a parent cell.
  .branch (.eq 13 12) 6, .op (.load 17 13), .op (.bin .add 17 9 17),
  .op (.store 17 0), .op (.bin .add 13 13 2), .jump 0,
  -- 6. Seed the search from the source.
  .op (.bin .add 17 8 6), .op (.load 17 17), .op (.bin .add 18 9 6),
  .op (.store 18 1), .op (.store 14 17), .op (.bin .add 14 14 1), .jump 13,
  -- 13. Inspect the top slot, then replace its pointer by the successor.
  .branch (.eq 14 10) 44, .op (.bin .sub 17 14 1), .op (.load 18 17),
  .branch (.eq 18 0) 42, .op (.bin .add 19 18 1), .op (.load 19 19),
  .op (.store 17 19),
  -- 20. Look up the parent of the target.
  .op (.load 19 18), .op (.bin .add 20 9 19), .op (.load 17 20),
  .branch (.eq 17 0) 25, .jump 13,
  -- 25. Read the flow and direction. Test residual capacity.
  .op (.bin .add 17 18 2), .op (.load 17 17), .op (.load 17 17),
  .op (.bin .add 21 18 4), .op (.load 21 21), .branch (.eq 21 0) 35,
  .op (.bin .add 21 18 3), .op (.load 21 21), .branch (.lt 17 21) 36,
  .jump 13, .branch (.eq 17 0) 13,
  -- 36. Discover the target, then push its row.
  .op (.bin .add 21 8 19), .op (.load 21 21), .op (.store 20 18),
  .op (.store 14 21), .op (.bin .add 14 14 1), .jump 13,
  -- 42. Pop an exhausted row.
  .op (.bin .sub 14 14 1), .jump 13,
  -- 44. No pending rows. Check the destination and budget.
  .op (.bin .add 17 9 7), .op (.load 17 17), .branch (.eq 17 0) 77,
  .branch (.eq 15 0) 78, .op (.bin .sub 15 15 1), .op (.copy 16 7), .jump 51,
  -- 51. Walk back to the source and push the dart pointers.
  .op (.bin .add 17 9 16), .op (.load 17 17), .branch (.lt 17 2) 59,
  .op (.bin .add 18 17 5), .op (.load 16 18), .op (.store 14 17),
  .op (.bin .add 14 14 1), .jump 51, .op (.copy 16 0), .jump 61,
  -- 61. Pop one dart. Update the indicated flow cell.
  .branch (.eq 14 10) 75, .op (.bin .sub 14 14 1), .op (.load 17 14),
  .op (.bin .add 18 17 2), .op (.load 18 18), .op (.load 19 18),
  .op (.bin .add 20 17 4), .op (.load 20 20), .branch (.eq 20 0) 72,
  .op (.bin .add 19 19 1), .jump 73, .op (.bin .sub 19 19 1),
  .op (.store 18 19), .jump 61,
  -- 75. Restart from the first diagonal. At 77 and 78 halt.
  .op (.copy 13 11), .jump 0, .halt 1, .halt 0]

theorem fixed : program.length = 79 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  src : ℕ
  dst : ℕ
  head : ℕ
  parent : ℕ
  stack : ℕ
  base : ℕ
  e : ℕ
  i : ℕ
  sp : ℕ
  budget : ℕ
  v : ℕ

def Bank.data (b : Bank) (x y z u t : ℕ) : Data 22 :=
  ⟨![0,1,2,3,4,5,b.src,b.dst,b.head,b.parent,b.stack,b.base,b.e,b.i,b.sp,b.budget,b.v,x,y,z,u,t],b.mem⟩

def atPC (pc : ℕ) (b : Bank) (x y z u t : ℕ) : State 22 := ⟨pc,b.data x y z u t⟩

def Tick (w pc : ℕ) (b : Bank) (pc' : ℕ) (b' : Bank) : Prop :=
  ∀ x y z u t, ∃ x' y' z' u' t' n, n ≤ 30 ∧
    Runs w program (atPC pc b x y z u t) (atPC pc' b' x' y' z' u' t') n

def Bank.clear (b : Bank) (u : ℕ) :=
  {b with mem := update b.mem (b.parent+u) 0, i := b.i+2}

def Bank.push (b : Bank) (u p : ℕ) :=
  {b with mem := update (update b.mem (b.parent+u) p) b.sp (b.mem (b.head+u)), sp := b.sp+1}

def Bank.pop (b : Bank) := {b with sp := b.sp-1}

def Bank.next (b : Bank) (p : ℕ) :=
  {b with mem := update b.mem (b.sp-1) (b.mem (p+1))}

def Bank.Usable (b : Bank) (p : ℕ) : Prop :=
  if b.mem (p+4) = 0 then 0 < b.mem (b.mem (p+2))
  else b.mem (b.mem (p+2)) < b.mem (p+3)

def Bank.beginBack (b : Bank) := {b with budget := b.budget-1, v := b.dst}

def Bank.back (b : Bank) (p : ℕ) :=
  {b with mem := update b.mem b.sp p, sp := b.sp+1, v := b.mem (p+5)}

def Bank.beginSend (b : Bank) := {b with v := 0}

def Bank.value (b : Bank) (p : ℕ) :=
  let a := b.mem (b.mem (p+2))
  if b.mem (p+4) = 0 then a-1 else a+1

def Bank.send (b : Bank) (p : ℕ) :=
  {b.pop with mem := update b.mem (b.mem (p+2)) (b.value p)}

def Bank.restart (b : Bank) := {b with i := b.base}

variable {w pc pc' p n u : ℕ} {b b' : Bank}

theorem halt (w : ℕ) (b : Bank) (ok : Bool) (x y z u t : ℕ) :
    step w program (atPC (haltPC ok) b x y z u t) = .halt ok.toNat := by
  cases ok
  · exact step_halt (i := 0) (s := atPC 78 b x y z u t) rfl
  exact step_halt (i := 1) (s := atPC 77 b x y z u t) rfl

theorem idle (w : ℕ) (b : Bank) (ok : Bool) :
    Tick w (haltPC ok) b (haltPC ok) b :=
  fun x y z u t => ⟨x,y,z,u,t,0,by decide,.refl _⟩

theorem Bank.bounded (hm : Slots.Words w b.mem) (h5 : Fits w 5)
    (hs : Fits w b.src) (hd : Fits w b.dst) (hh : Fits w b.head)
    (hp : Fits w b.parent) (ha : Fits w b.stack) (hl : Fits w b.base)
    (he : Fits w b.e) (hi : Fits w b.i) (hw : Fits w b.sp)
    (hk : Fits w b.budget) (hv : Fits w b.v) :
    (b.data 0 0 0 0 0).Bounded w := by
  refine ⟨?_,hm⟩
  intro r
  fin_cases r <;> first | assumption | (apply h5.of_le; simp [Bank.data])

private structure Reg where
  b : Bank
  x : ℕ
  y : ℕ
  z : ℕ
  u : ℕ
  t : ℕ

private def Reg.data (s : Reg) := s.b.data s.x s.y s.z s.u s.t
private def Reg.store (s : Reg) (a v : ℕ) :=
  {s with b := {s.b with mem := update s.b.mem a v}}

private def Reg.put (s : Reg) (r : Fin 22) (v : ℕ) : Reg :=
  match r.val with
  | 13 => {s with b := {s.b with i := v}}
  | 14 => {s with b := {s.b with sp := v}}
  | 15 => {s with b := {s.b with budget := v}}
  | 16 => {s with b := {s.b with v := v}}
  | 17 => {s with x := v}
  | 18 => {s with y := v}
  | 19 => {s with z := v}
  | 20 => {s with u := v}
  | 21 => {s with t := v}
  | _ => s

set_option maxHeartbeats 500000 in
private theorem Reg.set (s : Reg) (r : Fin 22) (v : ℕ) (hr : 13 ≤ r.val) :
    s.data.set r v = (s.put r v).data := by
  apply Data.ext
  · funext a
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) hr) | (fin_cases a <;> rfl)
  · fin_cases r <;> rfl

/-- An exact length instruction segment, with the final temporary
values hidden. The next segment accepts arbitrary temporary values. -/
private def Go (w pc : ℕ) (s : Reg) (pc' : ℕ) (b' : Bank) (n : ℕ) :=
  ∃ x y z u t, Runs w program ⟨pc,s.data⟩ (atPC pc' b' x y z u t) n

variable {s r : Reg} {j : ℕ}

private theorem here : Go w pc s pc s.b 0 :=
  ⟨s.x,s.y,s.z,s.u,s.t,.refl _⟩

private theorem tick (hn : n ≤ 30)
    (h : ∀ x y z u t, Go w pc ⟨b,x,y,z,u,t⟩ pc' b' n) : Tick w pc b pc' b' := by
  intro x y z u t
  obtain ⟨x',y',z',u',t',run⟩ := h x y z u t
  exact ⟨x',y',z',u',t',n,hn,run⟩

private theorem cons (h : Next w program ⟨pc,s.data⟩ ⟨j,r.data⟩)
    (g : Go w j r pc' b' n) : Go w pc s pc' b' (n+1) := by
  obtain ⟨x,y,z,u,t,run⟩ := g
  exact ⟨x,y,z,u,t,run.head _ _ _ _ h⟩

private theorem test (c : Cond 22) (j : ℕ) (hp : program[pc]? = some (.branch c j))
    (hc : c.Holds s.data) (g : Go w j s pc' b' n) : Go w pc s pc' b' (n+1) := by
  refine cons ?_ g
  unfold Next
  rw [step_branch (s := ⟨pc,s.data⟩) hp,if_pos hc]

private theorem miss (c : Cond 22) (j : ℕ) (hp : program[pc]? = some (.branch c j))
    (hc : ¬c.Holds s.data) (g : Go w (pc+1) s pc' b' n) : Go w pc s pc' b' (n+1) := by
  refine cons ?_ g
  unfold Next
  rw [step_branch (s := ⟨pc,s.data⟩) hp,if_neg hc]

private theorem jump (j : ℕ) (hp : program[pc]? = some (.jump j))
    (g : Go w j s pc' b' n) : Go w pc s pc' b' (n+1) :=
  cons (step_jump (s := ⟨pc,s.data⟩) hp) g

private theorem load (a d : Fin 22) (v : ℕ) (hp : program[pc]? = some (.op (.load a d)))
    (ha : 13 ≤ a.val) (hv : s.b.mem (s.data.regs d) = v)
    (g : Go w (pc+1) (s.put a v) pc' b' n) : Go w pc s pc' b' (n+1) := by
  refine cons (step_op (s := ⟨pc,s.data⟩) hp ?_) g
  rw [Op.eval_load,Reg.set _ _ _ ha,← hv]
  rfl

private theorem copy (a d : Fin 22) (v : ℕ) (hp : program[pc]? = some (.op (.copy a d)))
    (ha : 13 ≤ a.val) (hv : s.data.regs d = v)
    (g : Go w (pc+1) (s.put a v) pc' b' n) : Go w pc s pc' b' (n+1) := by
  refine cons (step_op (s := ⟨pc,s.data⟩) hp ?_) g
  rw [Op.eval_copy,hv,Reg.set _ _ _ ha]

private theorem alu (op : BinOp) (a d e : Fin 22) (v : ℕ)
    (hp : program[pc]? = some (.op (.bin op a d e))) (ha : 13 ≤ a.val)
    (hv : op.eval (s.data.regs d) (s.data.regs e) = v) (hw : Fits w v)
    (g : Go w (pc+1) (s.put a v) pc' b' n) : Go w pc s pc' b' (n+1) := by
  refine cons (step_op (s := ⟨pc,s.data⟩) hp ?_) g
  rw [Op.eval_bin,hv,Data.put_of_fits hw,Reg.set _ _ _ ha]

private theorem save (a d : Fin 22) (i v : ℕ) (hp : program[pc]? = some (.op (.store a d)))
    (hi : s.data.regs a = i) (hv : s.data.regs d = v)
    (g : Go w (pc+1) (s.store i v) pc' b' n) : Go w pc s pc' b' (n+1) := by
  subst i v
  exact cons (step_op (s := ⟨pc,s.data⟩) hp rfl) g

theorem clear (hi : b.i ≠ b.e) (hk : b.mem b.i = u) (wf : Fits w (b.i+2))
    (wa : Fits w (b.parent+u)) : Tick w clearPC b clearPC (b.clear u) := by
  refine tick (n := 6) (by decide) ?_
  intro x y z r t
  refine miss (.eq 13 12) 6 rfl hi ?_
  refine load 17 13 u rfl (by decide) hk ?_
  refine alu .add 17 9 17 (b.parent+u) rfl (by decide) rfl wa ?_
  refine save 17 0 (b.parent+u) 0 rfl rfl rfl ?_
  refine alu .add 13 13 2 (b.i+2) rfl (by decide) rfl wf ?_
  exact jump 0 rfl here

theorem seed (hi : b.i = b.e) (wh : Fits w (b.head+b.src)) (wa : Fits w (b.parent+b.src))
    (ws : Fits w (b.sp+1)) : Tick w clearPC b scanPC (b.push b.src 1) := by
  refine tick (n := 8) (by decide) ?_
  intro x y z r t
  refine test (.eq 13 12) 6 rfl hi ?_
  refine alu .add 17 8 6 (b.head+b.src) rfl (by decide) rfl wh ?_
  refine load 17 17 (b.mem (b.head+b.src)) rfl (by decide) rfl ?_
  refine alu .add 18 9 6 (b.parent+b.src) rfl (by decide) rfl wa ?_
  refine save 18 1 (b.parent+b.src) 1 rfl rfl rfl ?_
  refine save 14 17 b.sp (b.mem (b.head+b.src)) rfl rfl rfl ?_
  refine alu .add 14 14 1 (b.sp+1) rfl (by decide) rfl ws ?_
  exact jump 13 rfl here

theorem pop (ne : b.sp ≠ b.stack) (wp : Fits w b.sp) (h : b.mem (b.sp-1) = 0) :
    Tick w scanPC b scanPC b.pop := by
  refine tick (n := 6) (by decide) ?_
  intro x y z r t
  refine miss (.eq 14 10) 44 rfl ne ?_
  refine alu .sub 17 14 1 (b.sp-1) rfl (by decide) rfl (wp.of_le (Nat.sub_le _ _)) ?_
  refine load 18 17 0 rfl (by decide) h ?_
  refine test (.eq 18 0) 42 rfl rfl ?_
  refine alu .sub 14 14 1 (b.sp-1) rfl (by decide) rfl (wp.of_le (Nat.sub_le _ _)) ?_
  exact jump 13 rfl here

variable {x y z l t : ℕ}

/-- Advance the pointer before reading the target's parent. All
subsequent reads refer to the resulting memory. -/
private theorem advance (ne : b.sp ≠ b.stack) (wp : Fits w b.sp) (h : b.mem (b.sp-1) = p)
    (hp : p ≠ 0) (wf : Fits w (p+4)) (hu : (b.next p).mem p = u)
    (wa : Fits w (b.parent+u))
    (g : Go w 23 ⟨b.next p,(b.next p).mem (b.parent+u),p,u,b.parent+u,t⟩ pc' b' n) :
    Go w scanPC ⟨b,x,y,z,l,t⟩ pc' b' (n+10) := by
  refine miss (.eq 14 10) 44 rfl ne ?_
  refine alu .sub 17 14 1 (b.sp-1) rfl (by decide) rfl (wp.of_le (Nat.sub_le _ _)) ?_
  refine load 18 17 p rfl (by decide) h ?_
  refine miss (.eq 18 0) 42 rfl hp ?_
  refine alu .add 19 18 1 (p+1) rfl (by decide) rfl (wf.of_le (by omega)) ?_
  refine load 19 19 (b.mem (p+1)) rfl (by decide) rfl ?_
  refine save 17 19 (b.sp-1) (b.mem (p+1)) rfl rfl rfl ?_
  refine load 19 18 u rfl (by decide) hu ?_
  refine alu .add 20 9 19 (b.parent+u) rfl (by decide) rfl wa ?_
  exact load 17 20 ((b.next p).mem (b.parent+u)) rfl (by decide) rfl g

private theorem inspect (hz : b.mem (b.parent+u) = 0) (wf : Fits w (p+4))
    (g : Go w 30 ⟨b,b.mem (b.mem (p+2)),p,u,b.parent+u,b.mem (p+4)⟩ pc' b' n) :
    Go w 23 ⟨b,b.mem (b.parent+u),p,u,b.parent+u,t⟩ pc' b' (n+6) := by
  refine test (.eq 17 0) 25 rfl hz ?_
  refine alu .add 17 18 2 (p+2) rfl (by decide) rfl (wf.of_le (by omega)) ?_
  refine load 17 17 (b.mem (p+2)) rfl (by decide) rfl ?_
  refine load 17 17 (b.mem (b.mem (p+2))) rfl (by decide) rfl ?_
  refine alu .add 21 18 4 (p+4) rfl (by decide) rfl wf ?_
  exact load 21 21 (b.mem (p+4)) rfl (by decide) rfl g

private theorem forward (hd : b.mem (p+4) ≠ 0) (wf : Fits w (p+4))
    (g : Go w 33 ⟨b,x,p,u,b.parent+u,b.mem (p+3)⟩ pc' b' n) :
    Go w 30 ⟨b,x,p,u,b.parent+u,b.mem (p+4)⟩ pc' b' (n+3) := by
  refine miss (.eq 21 0) 35 rfl hd ?_
  refine alu .add 21 18 3 (p+3) rfl (by decide) rfl (wf.of_le (by omega)) ?_
  exact load 21 21 (b.mem (p+3)) rfl (by decide) rfl g

private theorem discover (wh : Fits w (b.head+u)) (ws : Fits w (b.sp+1)) :
    Go w 36 ⟨b,x,p,u,b.parent+u,t⟩ scanPC (b.push u p) 6 := by
  refine alu .add 21 8 19 (b.head+u) rfl (by decide) rfl wh ?_
  refine load 21 21 (b.mem (b.head+u)) rfl (by decide) rfl ?_
  refine save 20 18 (b.parent+u) p rfl rfl rfl ?_
  refine save 14 21 b.sp (b.mem (b.head+u)) rfl rfl rfl ?_
  refine alu .add 14 14 1 (b.sp+1) rfl (by decide) rfl ws ?_
  exact jump 13 rfl here

theorem skip (ne : b.sp ≠ b.stack) (wp : Fits w b.sp) (h : b.mem (b.sp-1) = p)
    (hp : p ≠ 0) (wf : Fits w (p+4)) (hu : (b.next p).mem p = u)
    (wa : Fits w (b.parent+u))
    (bad : ¬ ((b.next p).Usable p ∧ (b.next p).mem (b.parent+u) = 0)) :
    Tick w scanPC b scanPC (b.next p) := by
  by_cases hz : (b.next p).mem (b.parent+u) = 0
  · have no : ¬ (b.next p).Usable p := fun h => bad ⟨h,hz⟩
    by_cases hd : (b.next p).mem (p+4) = 0
    · rw [Bank.Usable,if_pos hd] at no
      refine tick (n := 18) (by decide) ?_
      intro x y z l t
      refine advance ne wp h hp wf hu wa ?_
      refine inspect hz wf ?_
      refine test (.eq 21 0) 35 rfl hd ?_
      exact test (.eq 17 0) 13 rfl (Nat.eq_zero_of_not_pos no) here
    rw [Bank.Usable,if_neg hd] at no
    refine tick (n := 21) (by decide) ?_
    intro x y z l t
    refine advance ne wp h hp wf hu wa ?_
    refine inspect hz wf ?_
    refine forward hd wf ?_
    exact miss (.lt 17 21) 36 rfl no (jump 13 rfl here)
  refine tick (n := 12) (by decide) ?_
  intro x y z l t
  refine advance ne wp h hp wf hu wa ?_
  exact miss (.eq 17 0) 25 rfl hz (jump 13 rfl here)

theorem fresh (ne : b.sp ≠ b.stack) (wp : Fits w b.sp) (h : b.mem (b.sp-1) = p)
    (hp : p ≠ 0) (wf : Fits w (p+4)) (hu : (b.next p).mem p = u)
    (wa : Fits w (b.parent+u))
    (good : (b.next p).Usable p ∧ (b.next p).mem (b.parent+u) = 0)
    (wh : Fits w (b.head+u)) (ws : Fits w (b.sp+1)) :
    Tick w scanPC b scanPC ((b.next p).push u p) := by
  obtain ⟨ok,hz⟩ := good
  by_cases hd : (b.next p).mem (p+4) = 0
  · rw [Bank.Usable,if_pos hd] at ok
    refine tick (n := 24) (by decide) ?_
    intro x y z l t
    refine advance ne wp h hp wf hu wa ?_
    refine inspect hz wf ?_
    refine test (.eq 21 0) 35 rfl hd ?_
    exact miss (.eq 17 0) 13 rfl ok.ne' (discover wh ws)
  rw [Bank.Usable,if_neg hd] at ok
  refine tick (n := 26) (by decide) ?_
  intro x y z l t
  refine advance ne wp h hp wf hu wa ?_
  refine inspect hz wf ?_
  refine forward hd wf ?_
  exact test (.lt 17 21) 36 rfl ok (discover wh ws)

private theorem empty (he : b.sp = b.stack) (wa : Fits w (b.parent+b.dst))
    (g : Go w 46 ⟨b,b.mem (b.parent+b.dst),y,z,l,t⟩ pc' b' n) :
    Go w scanPC ⟨b,x,y,z,l,t⟩ pc' b' (n+3) := by
  refine test (.eq 14 10) 44 rfl he ?_
  refine alu .add 17 9 7 (b.parent+b.dst) rfl (by decide) rfl wa ?_
  exact load 17 17 (b.mem (b.parent+b.dst)) rfl (by decide) rfl g

theorem success (he : b.sp = b.stack) (wa : Fits w (b.parent+b.dst))
    (h : b.mem (b.parent+b.dst) = 0) : Tick w scanPC b (haltPC true) b := by
  refine tick (n := 4) (by decide) ?_
  intro x y z l t
  refine empty he wa ?_
  exact test (.eq 17 0) 77 rfl h here

theorem failure (he : b.sp = b.stack) (wa : Fits w (b.parent+b.dst))
    (h : b.mem (b.parent+b.dst) ≠ 0) (hz : b.budget = 0) :
    Tick w scanPC b (haltPC false) b := by
  refine tick (n := 5) (by decide) ?_
  intro x y z l t
  refine empty he wa ?_
  refine miss (.eq 17 0) 77 rfl h ?_
  exact test (.eq 15 0) 78 rfl hz here

theorem augment (he : b.sp = b.stack) (wa : Fits w (b.parent+b.dst))
    (h : b.mem (b.parent+b.dst) ≠ 0) (hz : b.budget ≠ 0) (wb : Fits w b.budget) :
    Tick w scanPC b backPC b.beginBack := by
  refine tick (n := 8) (by decide) ?_
  intro x y z l t
  refine empty he wa ?_
  refine miss (.eq 17 0) 77 rfl h ?_
  refine miss (.eq 15 0) 78 rfl hz ?_
  refine alu .sub 15 15 1 (b.budget-1) rfl (by decide) rfl (wb.of_le (Nat.sub_le _ _)) ?_
  refine copy 16 7 b.dst rfl (by decide) rfl ?_
  exact jump 51 rfl here

theorem back (wa : Fits w (b.parent+b.v)) (h : b.mem (b.parent+b.v) = p)
    (hp : 2 ≤ p) (wf : Fits w (p+5)) (ws : Fits w (b.sp+1)) :
    Tick w backPC b backPC (b.back p) := by
  refine tick (n := 8) (by decide) ?_
  intro x y z l t
  refine alu .add 17 9 16 (b.parent+b.v) rfl (by decide) rfl wa ?_
  refine load 17 17 p rfl (by decide) h ?_
  refine miss (.lt 17 2) 59 rfl (Nat.not_lt.mpr hp) ?_
  refine alu .add 18 17 5 (p+5) rfl (by decide) rfl wf ?_
  refine load 16 18 (b.mem (p+5)) rfl (by decide) rfl ?_
  refine save 14 17 b.sp p rfl rfl rfl ?_
  refine alu .add 14 14 1 (b.sp+1) rfl (by decide) rfl ws ?_
  exact jump 51 rfl here

theorem beginSend (wa : Fits w (b.parent+b.v)) (h : b.mem (b.parent+b.v) < 2) :
    Tick w backPC b sendPC b.beginSend := by
  refine tick (n := 5) (by decide) ?_
  intro x y z l t
  refine alu .add 17 9 16 (b.parent+b.v) rfl (by decide) rfl wa ?_
  refine load 17 17 (b.mem (b.parent+b.v)) rfl (by decide) rfl ?_
  refine test (.lt 17 2) 59 rfl h ?_
  refine copy 16 0 0 rfl (by decide) rfl ?_
  exact jump 61 rfl here

private theorem fetch (ne : b.sp ≠ b.stack) (wp : Fits w b.sp)
    (h : b.mem (b.sp-1) = p) (wf : Fits w (p+4))
    (g : Go w 69 ⟨b.pop,p,b.mem (p+2),b.mem (b.mem (p+2)),b.mem (p+4),t⟩ pc' b' n) :
    Go w sendPC ⟨b,x,y,z,l,t⟩ pc' b' (n+8) := by
  refine miss (.eq 14 10) 75 rfl ne ?_
  refine alu .sub 14 14 1 (b.sp-1) rfl (by decide) rfl (wp.of_le (Nat.sub_le _ _)) ?_
  refine load 17 14 p rfl (by decide) h ?_
  refine alu .add 18 17 2 (p+2) rfl (by decide) rfl (wf.of_le (by omega)) ?_
  refine load 18 18 (b.mem (p+2)) rfl (by decide) rfl ?_
  refine load 19 18 (b.mem (b.mem (p+2))) rfl (by decide) rfl ?_
  refine alu .add 20 17 4 (p+4) rfl (by decide) rfl wf ?_
  exact load 20 20 (b.mem (p+4)) rfl (by decide) rfl g

theorem send (ne : b.sp ≠ b.stack) (wp : Fits w b.sp) (h : b.mem (b.sp-1) = p)
    (wf : Fits w (p+4)) (wv : Fits w (b.value p)) :
    Tick w sendPC b sendPC (b.send p) := by
  by_cases hd : b.mem (p+4) = 0
  · have he : b.mem (b.mem (p+2))-1 = b.value p := by simp [Bank.value,hd]
    refine tick (n := 12) (by decide) ?_
    intro x y z l t
    refine fetch ne wp h wf ?_
    refine test (.eq 20 0) 72 rfl hd ?_
    refine alu .sub 19 19 1 (b.value p) rfl (by decide) he wv ?_
    refine save 18 19 (b.mem (p+2)) (b.value p) rfl rfl rfl ?_
    exact jump 61 rfl here
  have he : b.mem (b.mem (p+2))+1 = b.value p := by simp [Bank.value,hd]
  refine tick (n := 13) (by decide) ?_
  intro x y z l t
  refine fetch ne wp h wf ?_
  refine miss (.eq 20 0) 72 rfl hd ?_
  refine alu .add 19 19 1 (b.value p) rfl (by decide) he wv ?_
  refine jump 73 rfl ?_
  refine save 18 19 (b.mem (p+2)) (b.value p) rfl rfl rfl ?_
  exact jump 61 rfl here

theorem restart (he : b.sp = b.stack) : Tick w sendPC b clearPC b.restart := by
  refine tick (n := 3) (by decide) ?_
  intro x y z l t
  refine test (.eq 14 10) 75 rfl he ?_
  refine copy 13 11 b.base rfl (by decide) rfl ?_
  exact jump 0 rfl here

/-- A tick preserves word bounds, without having to clear the temporary
registers at the next loop header. -/
theorem Tick.words (h : Tick w pc b pc' b') (hb : (b.data x y z l t).Bounded w) :
    Slots.Words w b'.mem := by
  obtain ⟨x',y',z',u',t',_,_,r⟩ := h x y z l t
  exact (r.bounded hb).2

end DFVS.Flat.FlowStep
