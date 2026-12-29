import RadixRun

/-! # Finding the first minimum of the hierarchy score on the width bank

The number of levels and the number of residues are both discovered
during the first score computation. No level table is needed.
-/
namespace DFVS.Flat.ProfileScore
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words)

def program : Program .standard 16 := [
  -- 0. Reset the level and score for this candidate.
  .op (.copy 7 0), .op (.copy 8 1), .op (.copy 9 1),
  .op (.copy 10 0),
  -- 4. Stop on reaching a period at least H.
  .op (.bin .mul 11 8 8), .branch (.lt 11 3) 7, .jump 26,
  -- 7. Initialize the anchor accumulator.
  .op (.bin .mod 12 4 11), .op (.copy 13 0), .op (.copy 14 0),
  -- 10. Test each one-based layer index.
  .branch (.eq 13 3) 20, .op (.bin .add 13 13 1), .op (.bin .mod 15 13 11),
  .branch (.eq 15 12) 15, .jump 10,
  -- 15. Add the matching width.
  .op (.bin .sub 15 13 1), .op (.bin .add 15 2 15), .op (.load 15 15),
  .op (.bin .add 14 14 15), .jump 10,
  -- 20. Weight the anchor, save the period, move up.
  .op (.bin .mul 14 8 14), .op (.bin .add 10 10 14), .op (.copy 9 11),
  .op (.bin .shiftLeft 8 1 8), .op (.bin .add 7 7 1), .jump 4,
  -- 26. Update the first minimum.
  .branch (.eq 4 0) 29, .branch (.lt 10 6) 29, .jump 31,
  .op (.copy 5 4), .op (.copy 6 10),
  -- 31. Stop after the previous period's final residue.
  .op (.bin .add 4 4 1), .branch (.eq 4 9) 34, .jump 0,
  .halt 5]

theorem fixed : program.length = 35 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  base : ℕ
  H : ℕ
  r : ℕ
  win : ℕ
  low : ℕ
  i : ℕ
  t : ℕ
  prev : ℕ
  total : ℕ
  u : ℕ
  target : ℕ
  j : ℕ
  s : ℕ
  tmp : ℕ

def Bank.data (x : Bank) : Data 16 :=
  ⟨![0,1,x.base,x.H,x.r,x.win,x.low,x.i,x.t,x.prev,
    x.total,x.u,x.target,x.j,x.s,x.tmp],x.mem⟩

def Bank.atPC (x : Bank) (p : ℕ) : State 16 := ⟨p,x.data⟩

def entry (M : Mem) (base H : ℕ) : Bank := ⟨M,base,H,0,0,0,0,0,0,0,0,0,0,0,0⟩

abbrev Run (w p : ℕ) (a : Bank) (q : ℕ) (b : Bank) (t : ℕ) :=
  Runs w program (a.atPC p) (b.atPC q) t

variable {w : ℕ}

theorem set_r (x : Bank) (y : ℕ) :
    x.data.set 4 y = ({x with r := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_win (x : Bank) (y : ℕ) :
    x.data.set 5 y = ({x with win := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_low (x : Bank) (y : ℕ) :
    x.data.set 6 y = ({x with low := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_i (x : Bank) (y : ℕ) :
    x.data.set 7 y = ({x with i := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_t (x : Bank) (y : ℕ) :
    x.data.set 8 y = ({x with t := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_prev (x : Bank) (y : ℕ) :
    x.data.set 9 y = ({x with prev := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_total (x : Bank) (y : ℕ) :
    x.data.set 10 y = ({x with total := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_u (x : Bank) (y : ℕ) :
    x.data.set 11 y = ({x with u := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_target (x : Bank) (y : ℕ) :
    x.data.set 12 y = ({x with target := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_j (x : Bank) (y : ℕ) :
    x.data.set 13 y = ({x with j := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_s (x : Bank) (y : ℕ) :
    x.data.set 14 y = ({x with s := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_tmp (x : Bank) (y : ℕ) :
    x.data.set 15 y = ({x with tmp := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem beginCandidate (x : Bank) :
    Run w 0 x 4 {x with i := 0, t := 1, prev := 1, total := 0} 4 := by
  let y0 := {x with i := 0}
  have s0 : Next w program (x.atPC 0) (y0.atPC 1) := by
    refine step_op (s := x.atPC 0) (o := .copy 7 0) rfl ?_
    exact congrArg some (set_i x _)
  let y1 := {y0 with t := 1}
  have s1 : Next w program (y0.atPC 1) (y1.atPC 2) := by
    refine step_op (s := y0.atPC 1) (o := .copy 8 1) rfl ?_
    exact congrArg some (set_t y0 _)
  let y2 := {y1 with prev := 1}
  have s2 : Next w program (y1.atPC 2) (y2.atPC 3) := by
    refine step_op (s := y1.atPC 2) (o := .copy 9 1) rfl ?_
    exact congrArg some (set_prev y1 _)
  let y3 := {y2 with total := 0}
  have s3 : Next w program (y2.atPC 3) (y3.atPC 4) := by
    refine step_op (s := y2.atPC 3) (o := .copy 10 0) rfl ?_
    exact congrArg some (set_total y2 _)
  exact .head _ _ _ _ s0 (.head _ _ _ _ s1 (.head _ _ _ _ s2 (
    .single s3)))

theorem openLevel (x : Bank)
    (f4 : Fits w (x.t*x.t)) (h5 : (x.t*x.t) < x.H)
    (f7 : Fits w (x.r%(x.t*x.t))) :
    Run w 4 x 10 {x with u := (x.t*x.t), target := (x.r%(x.t*x.t)), j := 0, s := 0} 5 := by
  let y4 := {x with u := (x.t*x.t)}
  have s0 : Next w program (x.atPC 4) (y4.atPC 5) := by
    refine step_op (s := x.atPC 4) (o := .bin .mul 11 8 8) rfl ?_
    change x.data.put w 11 (x.t*x.t) = _
    rw [Data.put_of_fits f4,set_u]
  have s1 : Next w program (y4.atPC 5) (y4.atPC 7) := by
    unfold Next
    rw [step_branch (c := .lt 11 3) (t := 7) rfl,
      if_pos (show (Cond.lt 11 3).Holds (y4.atPC 5).data from h5)]
    rfl
  let y7 := {y4 with target := (x.r%(x.t*x.t))}
  have s2 : Next w program (y4.atPC 7) (y7.atPC 8) := by
    refine step_op (s := y4.atPC 7) (o := .bin .mod 12 4 11) rfl ?_
    change y4.data.put w 12 (x.r%(x.t*x.t)) = _
    rw [Data.put_of_fits f7,set_target]
  let y8 := {y7 with j := 0}
  have s3 : Next w program (y7.atPC 8) (y8.atPC 9) := by
    refine step_op (s := y7.atPC 8) (o := .copy 13 0) rfl ?_
    exact congrArg some (set_j y7 _)
  let y9 := {y8 with s := 0}
  have s4 : Next w program (y8.atPC 9) (y9.atPC 10) := by
    refine step_op (s := y8.atPC 9) (o := .copy 14 0) rfl ?_
    exact congrArg some (set_s y8 _)
  exact .head _ _ _ _ s0 (.head _ _ _ _ s1 (.head _ _ _ _ s2 (
    .head _ _ _ _ s3 (.single s4))))

theorem finishLevel (x : Bank)
    (f4 : Fits w (x.t*x.t)) (h5 : ¬ ((x.t*x.t) < x.H)) :
    Run w 4 x 26 {x with u := (x.t*x.t)} 3 := by
  let y4 := {x with u := (x.t*x.t)}
  have s0 : Next w program (x.atPC 4) (y4.atPC 5) := by
    refine step_op (s := x.atPC 4) (o := .bin .mul 11 8 8) rfl ?_
    change x.data.put w 11 (x.t*x.t) = _
    rw [Data.put_of_fits f4,set_u]
  have s1 : Next w program (y4.atPC 5) (y4.atPC 6) := by
    unfold Next
    rw [step_branch (c := .lt 11 3) (t := 7) rfl,
      if_neg (show ¬(Cond.lt 11 3).Holds (y4.atPC 5).data from h5)]
    rfl
  have s2 : Next w program (y4.atPC 6) (y4.atPC 26) := by
    exact step_jump (s := y4.atPC 6) (t := 26) rfl
  exact .head _ _ _ _ s0 (.head _ _ _ _ s1 (.single s2))

theorem matchRow (x : Bank)
    (h10 : ¬ (x.j = x.H)) (f11 : Fits w (x.j+1))
    (f12 : Fits w ((x.j+1)%x.u)) (h13 : ((x.j+1)%x.u) = x.target)
    (f15 : Fits w ((x.j+1)-1)) (f16 : Fits w (x.base+((x.j+1)-1)))
    (f18 : Fits w (x.s+x.mem ((x.base+((x.j+1)-1))))) :
    Run w 10 x 10 {x with j := (x.j+1), s := (x.s+x.mem ((x.base+((x.j+1)-1)))), tmp := x.mem ((x.base+((x.j+1)-1)))} 9 := by
  have s0 : Next w program (x.atPC 10) (x.atPC 11) := by
    unfold Next
    rw [step_branch (c := .eq 13 3) (t := 20) rfl,
      if_neg (show ¬(Cond.eq 13 3).Holds (x.atPC 10).data from h10)]
    rfl
  let y11 := {x with j := (x.j+1)}
  have s1 : Next w program (x.atPC 11) (y11.atPC 12) := by
    refine step_op (s := x.atPC 11) (o := .bin .add 13 13 1) rfl ?_
    change x.data.put w 13 (x.j+1) = _
    rw [Data.put_of_fits f11,set_j]
  let y12 := {y11 with tmp := ((x.j+1)%x.u)}
  have s2 : Next w program (y11.atPC 12) (y12.atPC 13) := by
    refine step_op (s := y11.atPC 12) (o := .bin .mod 15 13 11) rfl ?_
    change y11.data.put w 15 ((x.j+1)%x.u) = _
    rw [Data.put_of_fits f12,set_tmp]
  have s3 : Next w program (y12.atPC 13) (y12.atPC 15) := by
    unfold Next
    rw [step_branch (c := .eq 15 12) (t := 15) rfl,
      if_pos (show (Cond.eq 15 12).Holds (y12.atPC 13).data from h13)]
    rfl
  let y15 := {y12 with tmp := ((x.j+1)-1)}
  have s4 : Next w program (y12.atPC 15) (y15.atPC 16) := by
    refine step_op (s := y12.atPC 15) (o := .bin .sub 15 13 1) rfl ?_
    change y12.data.put w 15 ((x.j+1)-1) = _
    rw [Data.put_of_fits f15,set_tmp]
  let y16 := {y15 with tmp := (x.base+((x.j+1)-1))}
  have s5 : Next w program (y15.atPC 16) (y16.atPC 17) := by
    refine step_op (s := y15.atPC 16) (o := .bin .add 15 2 15) rfl ?_
    change y15.data.put w 15 (x.base+((x.j+1)-1)) = _
    rw [Data.put_of_fits f16,set_tmp]
  let y17 := {y16 with tmp := x.mem ((x.base+((x.j+1)-1)))}
  have s6 : Next w program (y16.atPC 17) (y17.atPC 18) := by
    refine step_op (s := y16.atPC 17) (o := .load 15 15) rfl ?_
    exact congrArg some (set_tmp y16 _)
  let y18 := {y17 with s := (x.s+x.mem ((x.base+((x.j+1)-1))))}
  have s7 : Next w program (y17.atPC 18) (y18.atPC 19) := by
    refine step_op (s := y17.atPC 18) (o := .bin .add 14 14 15) rfl ?_
    change y17.data.put w 14 (x.s+x.mem ((x.base+((x.j+1)-1)))) = _
    rw [Data.put_of_fits f18,set_s]
  have s8 : Next w program (y18.atPC 19) (y18.atPC 10) := by
    exact step_jump (s := y18.atPC 19) (t := 10) rfl
  exact .head _ _ _ _ s0 (.head _ _ _ _ s1 (.head _ _ _ _ s2 (
    .head _ _ _ _ s3 (.head _ _ _ _ s4 (.head _ _ _ _ s5 (
    .head _ _ _ _ s6 (.head _ _ _ _ s7 (.single s8))))))))

theorem skipRow (x : Bank)
    (h10 : ¬ (x.j = x.H)) (f11 : Fits w (x.j+1))
    (f12 : Fits w ((x.j+1)%x.u)) (h13 : ¬ (((x.j+1)%x.u) = x.target)) :
    Run w 10 x 10 {x with j := (x.j+1), tmp := ((x.j+1)%x.u)} 5 := by
  have s0 : Next w program (x.atPC 10) (x.atPC 11) := by
    unfold Next
    rw [step_branch (c := .eq 13 3) (t := 20) rfl,
      if_neg (show ¬(Cond.eq 13 3).Holds (x.atPC 10).data from h10)]
    rfl
  let y11 := {x with j := (x.j+1)}
  have s1 : Next w program (x.atPC 11) (y11.atPC 12) := by
    refine step_op (s := x.atPC 11) (o := .bin .add 13 13 1) rfl ?_
    change x.data.put w 13 (x.j+1) = _
    rw [Data.put_of_fits f11,set_j]
  let y12 := {y11 with tmp := ((x.j+1)%x.u)}
  have s2 : Next w program (y11.atPC 12) (y12.atPC 13) := by
    refine step_op (s := y11.atPC 12) (o := .bin .mod 15 13 11) rfl ?_
    change y11.data.put w 15 ((x.j+1)%x.u) = _
    rw [Data.put_of_fits f12,set_tmp]
  have s3 : Next w program (y12.atPC 13) (y12.atPC 14) := by
    unfold Next
    rw [step_branch (c := .eq 15 12) (t := 15) rfl,
      if_neg (show ¬(Cond.eq 15 12).Holds (y12.atPC 13).data from h13)]
    rfl
  have s4 : Next w program (y12.atPC 14) (y12.atPC 10) := by
    exact step_jump (s := y12.atPC 14) (t := 10) rfl
  exact .head _ _ _ _ s0 (.head _ _ _ _ s1 (.head _ _ _ _ s2 (
    .head _ _ _ _ s3 (.single s4))))

theorem closeRow (x : Bank)
    (h10 : x.j = x.H) (f20 : Fits w (x.t*x.s))
    (f21 : Fits w (x.total+(x.t*x.s))) (f23 : Fits w (1 <<< x.t))
    (f24 : Fits w (x.i+1)) :
    Run w 10 x 4 {x with i := (x.i+1), t := (1 <<< x.t), prev := x.u, total := (x.total+(x.t*x.s)), s := (x.t*x.s)} 7 := by
  have s0 : Next w program (x.atPC 10) (x.atPC 20) := by
    unfold Next
    rw [step_branch (c := .eq 13 3) (t := 20) rfl,
      if_pos (show (Cond.eq 13 3).Holds (x.atPC 10).data from h10)]
    rfl
  let y20 := {x with s := (x.t*x.s)}
  have s1 : Next w program (x.atPC 20) (y20.atPC 21) := by
    refine step_op (s := x.atPC 20) (o := .bin .mul 14 8 14) rfl ?_
    change x.data.put w 14 (x.t*x.s) = _
    rw [Data.put_of_fits f20,set_s]
  let y21 := {y20 with total := (x.total+(x.t*x.s))}
  have s2 : Next w program (y20.atPC 21) (y21.atPC 22) := by
    refine step_op (s := y20.atPC 21) (o := .bin .add 10 10 14) rfl ?_
    change y20.data.put w 10 (x.total+(x.t*x.s)) = _
    rw [Data.put_of_fits f21,set_total]
  let y22 := {y21 with prev := x.u}
  have s3 : Next w program (y21.atPC 22) (y22.atPC 23) := by
    refine step_op (s := y21.atPC 22) (o := .copy 9 11) rfl ?_
    exact congrArg some (set_prev y21 _)
  let y23 := {y22 with t := (1 <<< x.t)}
  have s4 : Next w program (y22.atPC 23) (y23.atPC 24) := by
    refine step_op (s := y22.atPC 23) (o := .bin .shiftLeft 8 1 8) rfl ?_
    change y22.data.put w 8 (1 <<< x.t) = _
    rw [Data.put_of_fits f23,set_t]
  let y24 := {y23 with i := (x.i+1)}
  have s5 : Next w program (y23.atPC 24) (y24.atPC 25) := by
    refine step_op (s := y23.atPC 24) (o := .bin .add 7 7 1) rfl ?_
    change y23.data.put w 7 (x.i+1) = _
    rw [Data.put_of_fits f24,set_i]
  have s6 : Next w program (y24.atPC 25) (y24.atPC 4) := by
    exact step_jump (s := y24.atPC 25) (t := 4) rfl
  exact .head _ _ _ _ s0 (.head _ _ _ _ s1 (.head _ _ _ _ s2 (
    .head _ _ _ _ s3 (.head _ _ _ _ s4 (.head _ _ _ _ s5 (
    .single s6))))))

theorem firstScore (x : Bank)
    (h26 : x.r = 0) :
    Run w 26 x 31 {x with win := x.r, low := x.total} 3 := by
  have s0 : Next w program (x.atPC 26) (x.atPC 29) := by
    unfold Next
    rw [step_branch (c := .eq 4 0) (t := 29) rfl,
      if_pos (show (Cond.eq 4 0).Holds (x.atPC 26).data from h26)]
    rfl
  let y29 := {x with win := x.r}
  have s1 : Next w program (x.atPC 29) (y29.atPC 30) := by
    refine step_op (s := x.atPC 29) (o := .copy 5 4) rfl ?_
    exact congrArg some (set_win x _)
  let y30 := {y29 with low := x.total}
  have s2 : Next w program (y29.atPC 30) (y30.atPC 31) := by
    refine step_op (s := y29.atPC 30) (o := .copy 6 10) rfl ?_
    exact congrArg some (set_low y29 _)
  exact .head _ _ _ _ s0 (.head _ _ _ _ s1 (.single s2))

theorem lowerScore (x : Bank)
    (h26 : ¬ (x.r = 0)) (h27 : x.total < x.low) :
    Run w 26 x 31 {x with win := x.r, low := x.total} 4 := by
  have s0 : Next w program (x.atPC 26) (x.atPC 27) := by
    unfold Next
    rw [step_branch (c := .eq 4 0) (t := 29) rfl,
      if_neg (show ¬(Cond.eq 4 0).Holds (x.atPC 26).data from h26)]
    rfl
  have s1 : Next w program (x.atPC 27) (x.atPC 29) := by
    unfold Next
    rw [step_branch (c := .lt 10 6) (t := 29) rfl,
      if_pos (show (Cond.lt 10 6).Holds (x.atPC 27).data from h27)]
    rfl
  let y29 := {x with win := x.r}
  have s2 : Next w program (x.atPC 29) (y29.atPC 30) := by
    refine step_op (s := x.atPC 29) (o := .copy 5 4) rfl ?_
    exact congrArg some (set_win x _)
  let y30 := {y29 with low := x.total}
  have s3 : Next w program (y29.atPC 30) (y30.atPC 31) := by
    refine step_op (s := y29.atPC 30) (o := .copy 6 10) rfl ?_
    exact congrArg some (set_low y29 _)
  exact .head _ _ _ _ s0 (.head _ _ _ _ s1 (.head _ _ _ _ s2 (
    .single s3)))

theorem keepScore (x : Bank)
    (h26 : ¬ (x.r = 0)) (h27 : ¬ (x.total < x.low)) :
    Run w 26 x 31 x 3 := by
  have s0 : Next w program (x.atPC 26) (x.atPC 27) := by
    unfold Next
    rw [step_branch (c := .eq 4 0) (t := 29) rfl,
      if_neg (show ¬(Cond.eq 4 0).Holds (x.atPC 26).data from h26)]
    rfl
  have s1 : Next w program (x.atPC 27) (x.atPC 28) := by
    unfold Next
    rw [step_branch (c := .lt 10 6) (t := 29) rfl,
      if_neg (show ¬(Cond.lt 10 6).Holds (x.atPC 27).data from h27)]
    rfl
  have s2 : Next w program (x.atPC 28) (x.atPC 31) := by
    exact step_jump (s := x.atPC 28) (t := 31) rfl
  exact .head _ _ _ _ s0 (.head _ _ _ _ s1 (.single s2))

theorem advance (x : Bank)
    (f31 : Fits w (x.r+1)) (h32 : ¬ ((x.r+1) = x.prev)) :
    Run w 31 x 0 {x with r := (x.r+1)} 3 := by
  let y31 := {x with r := (x.r+1)}
  have s0 : Next w program (x.atPC 31) (y31.atPC 32) := by
    refine step_op (s := x.atPC 31) (o := .bin .add 4 4 1) rfl ?_
    change x.data.put w 4 (x.r+1) = _
    rw [Data.put_of_fits f31,set_r]
  have s1 : Next w program (y31.atPC 32) (y31.atPC 33) := by
    unfold Next
    rw [step_branch (c := .eq 4 9) (t := 34) rfl,
      if_neg (show ¬(Cond.eq 4 9).Holds (y31.atPC 32).data from h32)]
    rfl
  have s2 : Next w program (y31.atPC 33) (y31.atPC 0) := by
    exact step_jump (s := y31.atPC 33) (t := 0) rfl
  exact .head _ _ _ _ s0 (.head _ _ _ _ s1 (.single s2))

theorem finish (x : Bank)
    (f31 : Fits w (x.r+1)) (h32 : (x.r+1) = x.prev) :
    Run w 31 x 34 {x with r := (x.r+1)} 2 := by
  let y31 := {x with r := (x.r+1)}
  have s0 : Next w program (x.atPC 31) (y31.atPC 32) := by
    refine step_op (s := x.atPC 31) (o := .bin .add 4 4 1) rfl ?_
    change x.data.put w 4 (x.r+1) = _
    rw [Data.put_of_fits f31,set_r]
  have s1 : Next w program (y31.atPC 32) (y31.atPC 34) := by
    unfold Next
    rw [step_branch (c := .eq 4 9) (t := 34) rfl,
      if_pos (show (Cond.eq 4 9).Holds (y31.atPC 32).data from h32)]
    rfl
  exact .head _ _ _ _ s0 (.single s1)

end DFVS.Flat.ProfileScore
