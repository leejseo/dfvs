import TicketTally

/-! # Fixed source instructions for the sparse digit-prefix scan -/
namespace DFVS.Flat.TicketQuery.Seek
open Cslib.WordRAM
open Induce (Mem)

def program : Program .standard 17 := [
  .branch (.eq 8 6) 3, .op (.copy 14 2), .jump 4,
  .op (.copy 14 7), .branch (.eq 14 0) 31, .op (.bin .add 10 10 1),
  .op (.bin .mul 11 9 9), .op (.bin .shiftLeft 9 1 9), .op (.bin .mul 12 9 9),
  .op (.bin .mod 13 4 12), .op (.bin .mod 15 4 11), .branch (.eq 15 0) 13,
  .jump 14, .op (.copy 15 11), .branch (.lt 14 15) 28,
  .op (.bin .sub 16 15 1), .op (.bin .add 16 5 16), .op (.load 16 16),
  .op (.bin .add 10 10 16), .branch (.eq 15 1) 26, .op (.bin .add 16 8 1),
  .branch (.eq 16 3) 26, .op (.bin .mod 16 15 12), .branch (.eq 16 13) 25,
  .jump 26, .op (.bin .add 10 10 1), .op (.bin .add 15 15 11),
  .jump 14, .branch (.eq 8 6) 31, .op (.bin .add 8 8 1),
  .jump 0, .halt 10]

theorem fixed : Link.Fixed program := by unfold Link.Fixed;decide

structure Cache where
  H : ℕ
  L : ℕ
  r : ℕ
  base : ℕ
  i : ℕ
  last : ℕ

structure Reg where
  k : ℕ
  t : ℕ
  ptr : ℕ
  u : ℕ
  v : ℕ
  rv : ℕ
  m : ℕ
  j : ℕ
  tmp : ℕ

def Reg.data (x : Reg) (c : Cache) (M : Mem) : Data 17 :=
  ⟨![0,1,c.H,c.L,c.r,c.base,c.i,c.last,x.k,x.t,x.ptr,x.u,x.v,x.rv,x.m,x.j,x.tmp],M⟩

def Reg.atPC (x : Reg) (c : Cache) (M : Mem) (pc : ℕ) : State 17 :=
  ⟨pc,x.data c M⟩

variable {w : ℕ} (c : Cache) (M : Mem)

theorem set_k (x : Reg) (a : ℕ) :
    (x.data c M).set 8 a = ({x with k := a} : Reg).data c M := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

theorem set_t (x : Reg) (a : ℕ) :
    (x.data c M).set 9 a = ({x with t := a} : Reg).data c M := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

theorem set_ptr (x : Reg) (a : ℕ) :
    (x.data c M).set 10 a = ({x with ptr := a} : Reg).data c M := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

theorem set_u (x : Reg) (a : ℕ) :
    (x.data c M).set 11 a = ({x with u := a} : Reg).data c M := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

theorem set_v (x : Reg) (a : ℕ) :
    (x.data c M).set 12 a = ({x with v := a} : Reg).data c M := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

theorem set_rv (x : Reg) (a : ℕ) :
    (x.data c M).set 13 a = ({x with rv := a} : Reg).data c M := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

theorem set_m (x : Reg) (a : ℕ) :
    (x.data c M).set 14 a = ({x with m := a} : Reg).data c M := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

theorem set_j (x : Reg) (a : ℕ) :
    (x.data c M).set 15 a = ({x with j := a} : Reg).data c M := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

theorem set_tmp (x : Reg) (a : ℕ) :
    (x.data c M).set 16 a = ({x with tmp := a} : Reg).data c M := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

theorem whole (x : Reg)
    (h0 : ¬(x.k = c.i)) :
    Runs w program (x.atPC c M 0) (({x with m := c.H} : Reg).atPC c M 4) 3 := by
  have u0 : Next w program (x.atPC c M 0) (x.atPC c M 1) := by
    unfold Next
    rw [step_branch (c := .eq 8 6) (t := 3) rfl,if_neg
      (show ¬(Cond.eq 8 6).Holds (x.atPC c M 0).data from h0)]
    rfl
  let x1 := {x with m := c.H}
  have u1 : Next w program (x.atPC c M 1) (x1.atPC c M 2) := by
    refine step_op (s := x.atPC c M 1) (o := .copy 14 2) rfl ?_
    exact congrArg some (set_m c M x _)
  have u2 : Next w program (x1.atPC c M 2) (x1.atPC c M 4) := by
    exact step_jump (s := x1.atPC c M 2) (t := 4) rfl
  exact (.head _ _ _ _ u0 (.head _ _ _ _ u1 (.single u2)))

theorem part (x : Reg)
    (h0 : x.k = c.i) :
    Runs w program (x.atPC c M 0) (({x with m := c.last} : Reg).atPC c M 4) 2 := by
  have u0 : Next w program (x.atPC c M 0) (x.atPC c M 3) := by
    unfold Next
    rw [step_branch (c := .eq 8 6) (t := 3) rfl,if_pos
      (show (Cond.eq 8 6).Holds (x.atPC c M 0).data from h0)]
    rfl
  let x3 := {x with m := c.last}
  have u3 : Next w program (x.atPC c M 3) (x3.atPC c M 4) := by
    refine step_op (s := x.atPC c M 3) (o := .copy 14 7) rfl ?_
    exact congrArg some (set_m c M x _)
  exact (.head _ _ _ _ u0 (.single u3))

theorem none (x : Reg)
    (h4 : x.m = 0) :
    Runs w program (x.atPC c M 4) (x.atPC c M 31) 1 := by
  have u4 : Next w program (x.atPC c M 4) (x.atPC c M 31) := by
    unfold Next
    rw [step_branch (c := .eq 14 0) (t := 31) rfl,if_pos
      (show (Cond.eq 14 0).Holds (x.atPC c M 4).data from h4)]
    rfl
  exact (.single u4)

theorem beginLevel (x : Reg)
    (h4 : ¬(x.m = 0))
    (f5 : Fits w (x.ptr+1))
    (f6 : Fits w (x.t*x.t))
    (f7 : Fits w (1<<<x.t))
    (f8 : Fits w ((1<<<x.t)*(1<<<x.t)))
    (f9 : Fits w (c.r%((1<<<x.t)*(1<<<x.t))))
    (f10 : Fits w (c.r%(x.t*x.t))) :
    Runs w program (x.atPC c M 4) (({x with ptr := (x.ptr+1), u := (x.t*x.t), t := (1<<<x.t), v := ((1<<<x.t)*(1<<<x.t)), rv := (c.r%((1<<<x.t)*(1<<<x.t))), j := (c.r%(x.t*x.t))} : Reg).atPC c M 11) 7 := by
  have u4 : Next w program (x.atPC c M 4) (x.atPC c M 5) := by
    unfold Next
    rw [step_branch (c := .eq 14 0) (t := 31) rfl,if_neg
      (show ¬(Cond.eq 14 0).Holds (x.atPC c M 4).data from h4)]
    rfl
  let x5 := {x with ptr := (x.ptr+1)}
  have u5 : Next w program (x.atPC c M 5) (x5.atPC c M 6) := by
    refine step_op (s := x.atPC c M 5) (o := .bin .add 10 10 1) rfl ?_
    change (x.data c M).put w 10 (x.ptr+1) = _
    rw [Data.put_of_fits f5,set_ptr]
  let x6 := {x5 with u := (x.t*x.t)}
  have u6 : Next w program (x5.atPC c M 6) (x6.atPC c M 7) := by
    refine step_op (s := x5.atPC c M 6) (o := .bin .mul 11 9 9) rfl ?_
    change (x5.data c M).put w 11 (x.t*x.t) = _
    rw [Data.put_of_fits f6,set_u]
  let x7 := {x6 with t := (1<<<x.t)}
  have u7 : Next w program (x6.atPC c M 7) (x7.atPC c M 8) := by
    refine step_op (s := x6.atPC c M 7) (o := .bin .shiftLeft 9 1 9) rfl ?_
    change (x6.data c M).put w 9 (1<<<x.t) = _
    rw [Data.put_of_fits f7,set_t]
  let x8 := {x7 with v := ((1<<<x.t)*(1<<<x.t))}
  have u8 : Next w program (x7.atPC c M 8) (x8.atPC c M 9) := by
    refine step_op (s := x7.atPC c M 8) (o := .bin .mul 12 9 9) rfl ?_
    change (x7.data c M).put w 12 ((1<<<x.t)*(1<<<x.t)) = _
    rw [Data.put_of_fits f8,set_v]
  let x9 := {x8 with rv := (c.r%((1<<<x.t)*(1<<<x.t)))}
  have u9 : Next w program (x8.atPC c M 9) (x9.atPC c M 10) := by
    refine step_op (s := x8.atPC c M 9) (o := .bin .mod 13 4 12) rfl ?_
    change (x8.data c M).put w 13 (c.r%((1<<<x.t)*(1<<<x.t))) = _
    rw [Data.put_of_fits f9,set_rv]
  let x10 := {x9 with j := (c.r%(x.t*x.t))}
  have u10 : Next w program (x9.atPC c M 10) (x10.atPC c M 11) := by
    refine step_op (s := x9.atPC c M 10) (o := .bin .mod 15 4 11) rfl ?_
    change (x9.data c M).put w 15 (c.r%(x.t*x.t)) = _
    rw [Data.put_of_fits f10,set_j]
  exact (.head _ _ _ _ u4 (.head _ _ _ _ u5 (.head _ _ _ _ u6
    (.head _ _ _ _ u7 (.head _ _ _ _ u8 (.head _ _ _ _ u9
    (.single u10)))))))

theorem fromZero (x : Reg)
    (h11 : x.j = 0) :
    Runs w program (x.atPC c M 11) (({x with j := x.u} : Reg).atPC c M 14) 2 := by
  have u11 : Next w program (x.atPC c M 11) (x.atPC c M 13) := by
    unfold Next
    rw [step_branch (c := .eq 15 0) (t := 13) rfl,if_pos
      (show (Cond.eq 15 0).Holds (x.atPC c M 11).data from h11)]
    rfl
  let x13 := {x with j := x.u}
  have u13 : Next w program (x.atPC c M 13) (x13.atPC c M 14) := by
    refine step_op (s := x.atPC c M 13) (o := .copy 15 11) rfl ?_
    exact congrArg some (set_j c M x _)
  exact (.head _ _ _ _ u11 (.single u13))

theorem fromRest (x : Reg)
    (h11 : ¬(x.j = 0)) :
    Runs w program (x.atPC c M 11) (x.atPC c M 14) 2 := by
  have u11 : Next w program (x.atPC c M 11) (x.atPC c M 12) := by
    unfold Next
    rw [step_branch (c := .eq 15 0) (t := 13) rfl,if_neg
      (show ¬(Cond.eq 15 0).Holds (x.atPC c M 11).data from h11)]
    rfl
  have u12 : Next w program (x.atPC c M 12) (x.atPC c M 14) := by
    exact step_jump (s := x.atPC c M 12) (t := 14) rfl
  exact (.head _ _ _ _ u11 (.single u12))

theorem more (x : Reg)
    (h14 : ¬(x.m < x.j))
    (f15 : Fits w (x.j-1))
    (f16 : Fits w (c.base+(x.j-1)))
    (f18 : Fits w (x.ptr+(M (c.base+(x.j-1))))) :
    Runs w program (x.atPC c M 14) (({x with tmp := (M (c.base+(x.j-1))), ptr := (x.ptr+(M (c.base+(x.j-1))))} : Reg).atPC c M 19) 5 := by
  have u14 : Next w program (x.atPC c M 14) (x.atPC c M 15) := by
    unfold Next
    rw [step_branch (c := .lt 14 15) (t := 28) rfl,if_neg
      (show ¬(Cond.lt 14 15).Holds (x.atPC c M 14).data from h14)]
    rfl
  let x15 := {x with tmp := (x.j-1)}
  have u15 : Next w program (x.atPC c M 15) (x15.atPC c M 16) := by
    refine step_op (s := x.atPC c M 15) (o := .bin .sub 16 15 1) rfl ?_
    change (x.data c M).put w 16 (x.j-1) = _
    rw [Data.put_of_fits f15,set_tmp]
  let x16 := {x15 with tmp := (c.base+(x.j-1))}
  have u16 : Next w program (x15.atPC c M 16) (x16.atPC c M 17) := by
    refine step_op (s := x15.atPC c M 16) (o := .bin .add 16 5 16) rfl ?_
    change (x15.data c M).put w 16 (c.base+(x.j-1)) = _
    rw [Data.put_of_fits f16,set_tmp]
  let x17 := {x16 with tmp := (M (c.base+(x.j-1)))}
  have u17 : Next w program (x16.atPC c M 17) (x17.atPC c M 18) := by
    refine step_op (s := x16.atPC c M 17) (o := .load 16 16) rfl ?_
    exact congrArg some (set_tmp c M x16 _)
  let x18 := {x17 with ptr := (x.ptr+(M (c.base+(x.j-1))))}
  have u18 : Next w program (x17.atPC c M 18) (x18.atPC c M 19) := by
    refine step_op (s := x17.atPC c M 18) (o := .bin .add 10 10 16) rfl ?_
    change (x17.data c M).put w 10 (x.ptr+(M (c.base+(x.j-1)))) = _
    rw [Data.put_of_fits f18,set_ptr]
  exact (.head _ _ _ _ u14 (.head _ _ _ _ u15 (.head _ _ _ _ u16
    (.head _ _ _ _ u17 (.single u18)))))

theorem skipOne (x : Reg)
    (h19 : x.j = 1) :
    Runs w program (x.atPC c M 19) (x.atPC c M 26) 1 := by
  have u19 : Next w program (x.atPC c M 19) (x.atPC c M 26) := by
    unfold Next
    rw [step_branch (c := .eq 15 1) (t := 26) rfl,if_pos
      (show (Cond.eq 15 1).Holds (x.atPC c M 19).data from h19)]
    rfl
  exact (.single u19)

theorem skipRoot (x : Reg)
    (h19 : ¬(x.j = 1))
    (f20 : Fits w (x.k+1))
    (h21 : (x.k+1) = c.L) :
    Runs w program (x.atPC c M 19) (({x with tmp := (x.k+1)} : Reg).atPC c M 26) 3 := by
  have u19 : Next w program (x.atPC c M 19) (x.atPC c M 20) := by
    unfold Next
    rw [step_branch (c := .eq 15 1) (t := 26) rfl,if_neg
      (show ¬(Cond.eq 15 1).Holds (x.atPC c M 19).data from h19)]
    rfl
  let x20 := {x with tmp := (x.k+1)}
  have u20 : Next w program (x.atPC c M 20) (x20.atPC c M 21) := by
    refine step_op (s := x.atPC c M 20) (o := .bin .add 16 8 1) rfl ?_
    change (x.data c M).put w 16 (x.k+1) = _
    rw [Data.put_of_fits f20,set_tmp]
  have u21 : Next w program (x20.atPC c M 21) (x20.atPC c M 26) := by
    unfold Next
    rw [step_branch (c := .eq 16 3) (t := 26) rfl,if_pos
      (show (Cond.eq 16 3).Holds (x20.atPC c M 21).data from h21)]
    rfl
  exact (.head _ _ _ _ u19 (.head _ _ _ _ u20 (.single u21)))

theorem skipOther (x : Reg)
    (h19 : ¬(x.j = 1))
    (f20 : Fits w (x.k+1))
    (h21 : ¬((x.k+1) = c.L))
    (f22 : Fits w (x.j%x.v))
    (h23 : ¬((x.j%x.v) = x.rv)) :
    Runs w program (x.atPC c M 19) (({x with tmp := (x.j%x.v)} : Reg).atPC c M 26) 6 := by
  have u19 : Next w program (x.atPC c M 19) (x.atPC c M 20) := by
    unfold Next
    rw [step_branch (c := .eq 15 1) (t := 26) rfl,if_neg
      (show ¬(Cond.eq 15 1).Holds (x.atPC c M 19).data from h19)]
    rfl
  let x20 := {x with tmp := (x.k+1)}
  have u20 : Next w program (x.atPC c M 20) (x20.atPC c M 21) := by
    refine step_op (s := x.atPC c M 20) (o := .bin .add 16 8 1) rfl ?_
    change (x.data c M).put w 16 (x.k+1) = _
    rw [Data.put_of_fits f20,set_tmp]
  have u21 : Next w program (x20.atPC c M 21) (x20.atPC c M 22) := by
    unfold Next
    rw [step_branch (c := .eq 16 3) (t := 26) rfl,if_neg
      (show ¬(Cond.eq 16 3).Holds (x20.atPC c M 21).data from h21)]
    rfl
  let x22 := {x20 with tmp := (x.j%x.v)}
  have u22 : Next w program (x20.atPC c M 22) (x22.atPC c M 23) := by
    refine step_op (s := x20.atPC c M 22) (o := .bin .mod 16 15 12) rfl ?_
    change (x20.data c M).put w 16 (x.j%x.v) = _
    rw [Data.put_of_fits f22,set_tmp]
  have u23 : Next w program (x22.atPC c M 23) (x22.atPC c M 24) := by
    unfold Next
    rw [step_branch (c := .eq 16 13) (t := 25) rfl,if_neg
      (show ¬(Cond.eq 16 13).Holds (x22.atPC c M 23).data from h23)]
    rfl
  have u24 : Next w program (x22.atPC c M 24) (x22.atPC c M 26) := by
    exact step_jump (s := x22.atPC c M 24) (t := 26) rfl
  exact (.head _ _ _ _ u19 (.head _ _ _ _ u20 (.head _ _ _ _ u21
    (.head _ _ _ _ u22 (.head _ _ _ _ u23 (.single u24))))))

theorem increment (x : Reg)
    (h19 : ¬(x.j = 1))
    (f20 : Fits w (x.k+1))
    (h21 : ¬((x.k+1) = c.L))
    (f22 : Fits w (x.j%x.v))
    (h23 : (x.j%x.v) = x.rv)
    (f25 : Fits w (x.ptr+1)) :
    Runs w program (x.atPC c M 19) (({x with tmp := (x.j%x.v), ptr := (x.ptr+1)} : Reg).atPC c M 26) 6 := by
  have u19 : Next w program (x.atPC c M 19) (x.atPC c M 20) := by
    unfold Next
    rw [step_branch (c := .eq 15 1) (t := 26) rfl,if_neg
      (show ¬(Cond.eq 15 1).Holds (x.atPC c M 19).data from h19)]
    rfl
  let x20 := {x with tmp := (x.k+1)}
  have u20 : Next w program (x.atPC c M 20) (x20.atPC c M 21) := by
    refine step_op (s := x.atPC c M 20) (o := .bin .add 16 8 1) rfl ?_
    change (x.data c M).put w 16 (x.k+1) = _
    rw [Data.put_of_fits f20,set_tmp]
  have u21 : Next w program (x20.atPC c M 21) (x20.atPC c M 22) := by
    unfold Next
    rw [step_branch (c := .eq 16 3) (t := 26) rfl,if_neg
      (show ¬(Cond.eq 16 3).Holds (x20.atPC c M 21).data from h21)]
    rfl
  let x22 := {x20 with tmp := (x.j%x.v)}
  have u22 : Next w program (x20.atPC c M 22) (x22.atPC c M 23) := by
    refine step_op (s := x20.atPC c M 22) (o := .bin .mod 16 15 12) rfl ?_
    change (x20.data c M).put w 16 (x.j%x.v) = _
    rw [Data.put_of_fits f22,set_tmp]
  have u23 : Next w program (x22.atPC c M 23) (x22.atPC c M 25) := by
    unfold Next
    rw [step_branch (c := .eq 16 13) (t := 25) rfl,if_pos
      (show (Cond.eq 16 13).Holds (x22.atPC c M 23).data from h23)]
    rfl
  let x25 := {x22 with ptr := (x.ptr+1)}
  have u25 : Next w program (x22.atPC c M 25) (x25.atPC c M 26) := by
    refine step_op (s := x22.atPC c M 25) (o := .bin .add 10 10 1) rfl ?_
    change (x22.data c M).put w 10 (x.ptr+1) = _
    rw [Data.put_of_fits f25,set_ptr]
  exact (.head _ _ _ _ u19 (.head _ _ _ _ u20 (.head _ _ _ _ u21
    (.head _ _ _ _ u22 (.head _ _ _ _ u23 (.single u25))))))

theorem advance (x : Reg)
    (f26 : Fits w (x.j+x.u)) :
    Runs w program (x.atPC c M 26) (({x with j := (x.j+x.u)} : Reg).atPC c M 14) 2 := by
  let x26 := {x with j := (x.j+x.u)}
  have u26 : Next w program (x.atPC c M 26) (x26.atPC c M 27) := by
    refine step_op (s := x.atPC c M 26) (o := .bin .add 15 15 11) rfl ?_
    change (x.data c M).put w 15 (x.j+x.u) = _
    rw [Data.put_of_fits f26,set_j]
  have u27 : Next w program (x26.atPC c M 27) (x26.atPC c M 14) := by
    exact step_jump (s := x26.atPC c M 27) (t := 14) rfl
  exact (.head _ _ _ _ u26 (.single u27))

theorem close (x : Reg)
    (h14 : x.m < x.j) :
    Runs w program (x.atPC c M 14) (x.atPC c M 28) 1 := by
  have u14 : Next w program (x.atPC c M 14) (x.atPC c M 28) := by
    unfold Next
    rw [step_branch (c := .lt 14 15) (t := 28) rfl,if_pos
      (show (Cond.lt 14 15).Holds (x.atPC c M 14).data from h14)]
    rfl
  exact (.single u14)

theorem nextLevel (x : Reg)
    (h28 : ¬(x.k = c.i))
    (f29 : Fits w (x.k+1)) :
    Runs w program (x.atPC c M 28) (({x with k := (x.k+1)} : Reg).atPC c M 0) 3 := by
  have u28 : Next w program (x.atPC c M 28) (x.atPC c M 29) := by
    unfold Next
    rw [step_branch (c := .eq 8 6) (t := 31) rfl,if_neg
      (show ¬(Cond.eq 8 6).Holds (x.atPC c M 28).data from h28)]
    rfl
  let x29 := {x with k := (x.k+1)}
  have u29 : Next w program (x.atPC c M 29) (x29.atPC c M 30) := by
    refine step_op (s := x.atPC c M 29) (o := .bin .add 8 8 1) rfl ?_
    change (x.data c M).put w 8 (x.k+1) = _
    rw [Data.put_of_fits f29,set_k]
  have u30 : Next w program (x29.atPC c M 30) (x29.atPC c M 0) := by
    exact step_jump (s := x29.atPC c M 30) (t := 0) rfl
  exact (.head _ _ _ _ u28 (.head _ _ _ _ u29 (.single u30)))

theorem finish (x : Reg)
    (h28 : x.k = c.i) :
    Runs w program (x.atPC c M 28) (x.atPC c M 31) 1 := by
  have u28 : Next w program (x.atPC c M 28) (x.atPC c M 31) := by
    unfold Next
    rw [step_branch (c := .eq 8 6) (t := 31) rfl,if_pos
      (show (Cond.eq 8 6).Holds (x.atPC c M 28).data from h28)]
    rfl
  exact (.single u28)

end DFVS.Flat.TicketQuery.Seek
