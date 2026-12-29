import RowControl

/-! # Instruction paths between requests -/
namespace DFVS.Flat.RowControl
open Cslib.WordRAM
open Induce (Mem)
variable {w : ℕ} (c : Cache) (M : Mem) (out : ℕ)

theorem maskStart (x : Bank)
    (f0 : Fits w (c.L-1)) (h1 : ¬ (x.i = (c.L-1)))
    (f2 : Fits w (x.i+1)) (f3 : Fits w (1 <<< x.t))
    (f4 : Fits w ((1 <<< x.t)*(1 <<< x.t))) (f5 : Fits w (c.r%((1 <<< x.t)*(1 <<< x.t)))) :
    Quiet w c M out 0 x 8 {x with i := (x.i+1), t := (1 <<< x.t), u := ((1 <<< x.t)*(1 <<< x.t)), ru := (c.r%((1 <<< x.t)*(1 <<< x.t))), j := 0, s := 0, tmp := (c.L-1)} 8 := by
  let y0 := {x with tmp := (c.L-1)}
  have s0 : Next w program (x.atPC c M out 0) (y0.atPC c M out 1) := by
    refine step_op (s := x.atPC c M out 0) (o := .bin .sub 17 5 1) rfl ?_
    change (x.data c M out).put w 17 (c.L-1) = _
    rw [Data.put_of_fits f0,set_tmp]
  have s1 : Next w program (y0.atPC c M out 1) (y0.atPC c M out 2) := by
    unfold Next
    rw [step_branch (c := .eq 7 17) (t := 21) rfl,
      if_neg (show ¬(Cond.eq 7 17).Holds (y0.atPC c M out 1).data from h1)]
    rfl
  let y2 := {y0 with i := (x.i+1)}
  have s2 : Next w program (y0.atPC c M out 2) (y2.atPC c M out 3) := by
    refine step_op (s := y0.atPC c M out 2) (o := .bin .add 7 7 1) rfl ?_
    change (y0.data c M out).put w 7 (x.i+1) = _
    rw [Data.put_of_fits f2,set_i]
  let y3 := {y2 with t := (1 <<< x.t)}
  have s3 : Next w program (y2.atPC c M out 3) (y3.atPC c M out 4) := by
    refine step_op (s := y2.atPC c M out 3) (o := .bin .shiftLeft 8 1 8) rfl ?_
    change (y2.data c M out).put w 8 (1 <<< x.t) = _
    rw [Data.put_of_fits f3,set_t]
  let y4 := {y3 with u := ((1 <<< x.t)*(1 <<< x.t))}
  have s4 : Next w program (y3.atPC c M out 4) (y4.atPC c M out 5) := by
    refine step_op (s := y3.atPC c M out 4) (o := .bin .mul 9 8 8) rfl ?_
    change (y3.data c M out).put w 9 ((1 <<< x.t)*(1 <<< x.t)) = _
    rw [Data.put_of_fits f4,set_u]
  let y5 := {y4 with ru := (c.r%((1 <<< x.t)*(1 <<< x.t)))}
  have s5 : Next w program (y4.atPC c M out 5) (y5.atPC c M out 6) := by
    refine step_op (s := y4.atPC c M out 5) (o := .bin .mod 10 6 9) rfl ?_
    change (y4.data c M out).put w 10 (c.r%((1 <<< x.t)*(1 <<< x.t))) = _
    rw [Data.put_of_fits f5,set_ru]
  let y6 := {y5 with j := 0}
  have s6 : Next w program (y5.atPC c M out 6) (y6.atPC c M out 7) := by
    refine step_op (s := y5.atPC c M out 6) (o := .copy 13 0) rfl ?_
    exact congrArg some (set_j c M out y5 _)
  let y7 := {y6 with s := 0}
  have s7 : Next w program (y6.atPC c M out 7) (y7.atPC c M out 8) := by
    refine step_op (s := y6.atPC c M out 7) (o := .copy 16 0) rfl ?_
    exact congrArg some (set_s c M out y6 _)
  exact .cons rfl s0 (.cons rfl s1 (.cons rfl s2 (
    .cons rfl s3 (.cons rfl s4 (.cons rfl s5 (
    .cons rfl s6 (.cons rfl s7 .done)))))))

theorem maskDone (x : Bank)
    (f0 : Fits w (c.L-1)) (h1 : x.i = (c.L-1)) :
    Quiet w c M out 0 x 22 {x with j := 0, tmp := (c.L-1)} 3 := by
  let y0 := {x with tmp := (c.L-1)}
  have s0 : Next w program (x.atPC c M out 0) (y0.atPC c M out 1) := by
    refine step_op (s := x.atPC c M out 0) (o := .bin .sub 17 5 1) rfl ?_
    change (x.data c M out).put w 17 (c.L-1) = _
    rw [Data.put_of_fits f0,set_tmp]
  have s1 : Next w program (y0.atPC c M out 1) (y0.atPC c M out 21) := by
    unfold Next
    rw [step_branch (c := .eq 7 17) (t := 21) rfl,
      if_pos (show (Cond.eq 7 17).Holds (y0.atPC c M out 1).data from h1)]
    rfl
  let y21 := {y0 with j := 0}
  have s2 : Next w program (y0.atPC c M out 21) (y21.atPC c M out 22) := by
    refine step_op (s := y0.atPC c M out 21) (o := .copy 13 0) rfl ?_
    exact congrArg some (set_j c M out y0 _)
  exact .cons rfl s0 (.cons rfl s1 (.cons rfl s2 .done))

theorem maskAdd (x : Bank)
    (h8 : ¬ (x.j = c.H)) (f9 : Fits w (x.j+1))
    (f10 : Fits w ((x.j+1)%x.u)) (h11 : ((x.j+1)%x.u) = x.ru)
    (f13 : Fits w ((x.j+1)-1)) (f14 : Fits w (c.base+((x.j+1)-1)))
    (f16 : Fits w (x.s+M ((c.base+((x.j+1)-1))))) :
    Quiet w c M out 8 x 8 {x with j := (x.j+1), s := (x.s+M ((c.base+((x.j+1)-1)))), tmp := M ((c.base+((x.j+1)-1)))} 9 := by
  have s0 : Next w program (x.atPC c M out 8) (x.atPC c M out 9) := by
    unfold Next
    rw [step_branch (c := .eq 13 4) (t := 18) rfl,
      if_neg (show ¬(Cond.eq 13 4).Holds (x.atPC c M out 8).data from h8)]
    rfl
  let y9 := {x with j := (x.j+1)}
  have s1 : Next w program (x.atPC c M out 9) (y9.atPC c M out 10) := by
    refine step_op (s := x.atPC c M out 9) (o := .bin .add 13 13 1) rfl ?_
    change (x.data c M out).put w 13 (x.j+1) = _
    rw [Data.put_of_fits f9,set_j]
  let y10 := {y9 with tmp := ((x.j+1)%x.u)}
  have s2 : Next w program (y9.atPC c M out 10) (y10.atPC c M out 11) := by
    refine step_op (s := y9.atPC c M out 10) (o := .bin .mod 17 13 9) rfl ?_
    change (y9.data c M out).put w 17 ((x.j+1)%x.u) = _
    rw [Data.put_of_fits f10,set_tmp]
  have s3 : Next w program (y10.atPC c M out 11) (y10.atPC c M out 13) := by
    unfold Next
    rw [step_branch (c := .eq 17 10) (t := 13) rfl,
      if_pos (show (Cond.eq 17 10).Holds (y10.atPC c M out 11).data from h11)]
    rfl
  let y13 := {y10 with tmp := ((x.j+1)-1)}
  have s4 : Next w program (y10.atPC c M out 13) (y13.atPC c M out 14) := by
    refine step_op (s := y10.atPC c M out 13) (o := .bin .sub 17 13 1) rfl ?_
    change (y10.data c M out).put w 17 ((x.j+1)-1) = _
    rw [Data.put_of_fits f13,set_tmp]
  let y14 := {y13 with tmp := (c.base+((x.j+1)-1))}
  have s5 : Next w program (y13.atPC c M out 14) (y14.atPC c M out 15) := by
    refine step_op (s := y13.atPC c M out 14) (o := .bin .add 17 2 17) rfl ?_
    change (y13.data c M out).put w 17 (c.base+((x.j+1)-1)) = _
    rw [Data.put_of_fits f14,set_tmp]
  let y15 := {y14 with tmp := M ((c.base+((x.j+1)-1)))}
  have s6 : Next w program (y14.atPC c M out 15) (y15.atPC c M out 16) := by
    refine step_op (s := y14.atPC c M out 15) (o := .load 17 17) rfl ?_
    exact congrArg some (set_tmp c M out y14 _)
  let y16 := {y15 with s := (x.s+M ((c.base+((x.j+1)-1))))}
  have s7 : Next w program (y15.atPC c M out 16) (y16.atPC c M out 17) := by
    refine step_op (s := y15.atPC c M out 16) (o := .bin .add 16 16 17) rfl ?_
    change (y15.data c M out).put w 16 (x.s+M ((c.base+((x.j+1)-1)))) = _
    rw [Data.put_of_fits f16,set_s]
  have s8 : Next w program (y16.atPC c M out 17) (y16.atPC c M out 8) := by
    exact step_jump (s := y16.atPC c M out 17) (t := 8) rfl
  exact .cons rfl s0 (.cons rfl s1 (.cons rfl s2 (
    .cons rfl s3 (.cons rfl s4 (.cons rfl s5 (
    .cons rfl s6 (.cons rfl s7 (.cons rfl s8 .done))))))))

theorem maskSkip (x : Bank)
    (h8 : ¬ (x.j = c.H)) (f9 : Fits w (x.j+1))
    (f10 : Fits w ((x.j+1)%x.u)) (h11 : ¬ (((x.j+1)%x.u) = x.ru)) :
    Quiet w c M out 8 x 8 {x with j := (x.j+1), tmp := ((x.j+1)%x.u)} 5 := by
  have s0 : Next w program (x.atPC c M out 8) (x.atPC c M out 9) := by
    unfold Next
    rw [step_branch (c := .eq 13 4) (t := 18) rfl,
      if_neg (show ¬(Cond.eq 13 4).Holds (x.atPC c M out 8).data from h8)]
    rfl
  let y9 := {x with j := (x.j+1)}
  have s1 : Next w program (x.atPC c M out 9) (y9.atPC c M out 10) := by
    refine step_op (s := x.atPC c M out 9) (o := .bin .add 13 13 1) rfl ?_
    change (x.data c M out).put w 13 (x.j+1) = _
    rw [Data.put_of_fits f9,set_j]
  let y10 := {y9 with tmp := ((x.j+1)%x.u)}
  have s2 : Next w program (y9.atPC c M out 10) (y10.atPC c M out 11) := by
    refine step_op (s := y9.atPC c M out 10) (o := .bin .mod 17 13 9) rfl ?_
    change (y9.data c M out).put w 17 ((x.j+1)%x.u) = _
    rw [Data.put_of_fits f10,set_tmp]
  have s3 : Next w program (y10.atPC c M out 11) (y10.atPC c M out 12) := by
    unfold Next
    rw [step_branch (c := .eq 17 10) (t := 13) rfl,
      if_neg (show ¬(Cond.eq 17 10).Holds (y10.atPC c M out 11).data from h11)]
    rfl
  have s4 : Next w program (y10.atPC c M out 12) (y10.atPC c M out 8) := by
    exact step_jump (s := y10.atPC c M out 12) (t := 8) rfl
  exact .cons rfl s0 (.cons rfl s1 (.cons rfl s2 (
    .cons rfl s3 (.cons rfl s4 .done))))

theorem maskEnd (x : Bank)
    (h8 : x.j = c.H) :
    Quiet w c M out 8 x 18 x 1 := by
  have s0 : Next w program (x.atPC c M out 8) (x.atPC c M out 18) := by
    unfold Next
    rw [step_branch (c := .eq 13 4) (t := 18) rfl,
      if_pos (show (Cond.eq 13 4).Holds (x.atPC c M out 8).data from h8)]
    rfl
  exact .cons rfl s0 .done

theorem maskNext (x : Bank) :
    Quiet w c M out 19 x 0 {x with d := x.s} 2 := by
  let y19 := {x with d := x.s}
  have s0 : Next w program (x.atPC c M out 19) (y19.atPC c M out 20) := by
    refine step_op (s := x.atPC c M out 19) (o := .copy 15 16) rfl ?_
    exact congrArg some (set_d c M out x _)
  have s1 : Next w program (y19.atPC c M out 20) (y19.atPC c M out 0) := by
    exact step_jump (s := y19.atPC c M out 20) (t := 0) rfl
  exact .cons rfl s0 (.cons rfl s1 .done)

theorem cutRead (x : Bank)
    (h22 : ¬ (x.j = c.H)) (f23 : Fits w (c.z+x.j)) :
    Quiet w c M out 22 x 25 {x with tmp := M ((c.z+x.j))} 3 := by
  have s0 : Next w program (x.atPC c M out 22) (x.atPC c M out 23) := by
    unfold Next
    rw [step_branch (c := .eq 13 4) (t := 28) rfl,
      if_neg (show ¬(Cond.eq 13 4).Holds (x.atPC c M out 22).data from h22)]
    rfl
  let y23 := {x with tmp := (c.z+x.j)}
  have s1 : Next w program (x.atPC c M out 23) (y23.atPC c M out 24) := by
    refine step_op (s := x.atPC c M out 23) (o := .bin .add 17 3 13) rfl ?_
    change (x.data c M out).put w 17 (c.z+x.j) = _
    rw [Data.put_of_fits f23,set_tmp]
  let y24 := {y23 with tmp := M ((c.z+x.j))}
  have s2 : Next w program (y23.atPC c M out 24) (y24.atPC c M out 25) := by
    refine step_op (s := y23.atPC c M out 24) (o := .load 17 17) rfl ?_
    exact congrArg some (set_tmp c M out y23 _)
  exact .cons rfl s0 (.cons rfl s1 (.cons rfl s2 .done))

theorem cutNext (x : Bank)
    (f26 : Fits w (x.j+1)) :
    Quiet w c M out 26 x 22 {x with j := (x.j+1)} 2 := by
  let y26 := {x with j := (x.j+1)}
  have s0 : Next w program (x.atPC c M out 26) (y26.atPC c M out 27) := by
    refine step_op (s := x.atPC c M out 26) (o := .bin .add 13 13 1) rfl ?_
    change (x.data c M out).put w 13 (x.j+1) = _
    rw [Data.put_of_fits f26,set_j]
  have s1 : Next w program (y26.atPC c M out 27) (y26.atPC c M out 22) := by
    exact step_jump (s := y26.atPC c M out 27) (t := 22) rfl
  exact .cons rfl s0 (.cons rfl s1 .done)

theorem cutDone (x : Bank)
    (h22 : x.j = c.H) :
    Quiet w c M out 22 x 30 {x with i := 0, t := 1} 3 := by
  have s0 : Next w program (x.atPC c M out 22) (x.atPC c M out 28) := by
    unfold Next
    rw [step_branch (c := .eq 13 4) (t := 28) rfl,
      if_pos (show (Cond.eq 13 4).Holds (x.atPC c M out 22).data from h22)]
    rfl
  let y28 := {x with i := 0}
  have s1 : Next w program (x.atPC c M out 28) (y28.atPC c M out 29) := by
    refine step_op (s := x.atPC c M out 28) (o := .copy 7 0) rfl ?_
    exact congrArg some (set_i c M out x _)
  let y29 := {y28 with t := 1}
  have s2 : Next w program (y28.atPC c M out 29) (y29.atPC c M out 30) := by
    refine step_op (s := y28.atPC c M out 29) (o := .copy 8 1) rfl ?_
    exact congrArg some (set_t c M out y28 _)
  exact .cons rfl s0 (.cons rfl s1 (.cons rfl s2 .done))

theorem planStart (x : Bank)
    (h30 : ¬ (x.i = c.L)) (f31 : Fits w (x.t*x.t))
    (f32 : Fits w (c.r%(x.t*x.t))) (f33 : Fits w (x.i+1))
    (f34 : Fits w (1 <<< x.t)) (f35 : Fits w ((1 <<< x.t)*(1 <<< x.t)))
    (f36 : Fits w (c.r%((1 <<< x.t)*(1 <<< x.t)))) :
    Quiet w c M out 30 x 38 {x with i := (x.i+1), t := (1 <<< x.t), u := (x.t*x.t), ru := (c.r%(x.t*x.t)), v := ((1 <<< x.t)*(1 <<< x.t)), rv := (c.r%((1 <<< x.t)*(1 <<< x.t))), j := 0} 8 := by
  have s0 : Next w program (x.atPC c M out 30) (x.atPC c M out 31) := by
    unfold Next
    rw [step_branch (c := .eq 7 5) (t := 67) rfl,
      if_neg (show ¬(Cond.eq 7 5).Holds (x.atPC c M out 30).data from h30)]
    rfl
  let y31 := {x with u := (x.t*x.t)}
  have s1 : Next w program (x.atPC c M out 31) (y31.atPC c M out 32) := by
    refine step_op (s := x.atPC c M out 31) (o := .bin .mul 9 8 8) rfl ?_
    change (x.data c M out).put w 9 (x.t*x.t) = _
    rw [Data.put_of_fits f31,set_u]
  let y32 := {y31 with ru := (c.r%(x.t*x.t))}
  have s2 : Next w program (y31.atPC c M out 32) (y32.atPC c M out 33) := by
    refine step_op (s := y31.atPC c M out 32) (o := .bin .mod 10 6 9) rfl ?_
    change (y31.data c M out).put w 10 (c.r%(x.t*x.t)) = _
    rw [Data.put_of_fits f32,set_ru]
  let y33 := {y32 with i := (x.i+1)}
  have s3 : Next w program (y32.atPC c M out 33) (y33.atPC c M out 34) := by
    refine step_op (s := y32.atPC c M out 33) (o := .bin .add 7 7 1) rfl ?_
    change (y32.data c M out).put w 7 (x.i+1) = _
    rw [Data.put_of_fits f33,set_i]
  let y34 := {y33 with t := (1 <<< x.t)}
  have s4 : Next w program (y33.atPC c M out 34) (y34.atPC c M out 35) := by
    refine step_op (s := y33.atPC c M out 34) (o := .bin .shiftLeft 8 1 8) rfl ?_
    change (y33.data c M out).put w 8 (1 <<< x.t) = _
    rw [Data.put_of_fits f34,set_t]
  let y35 := {y34 with v := ((1 <<< x.t)*(1 <<< x.t))}
  have s5 : Next w program (y34.atPC c M out 35) (y35.atPC c M out 36) := by
    refine step_op (s := y34.atPC c M out 35) (o := .bin .mul 11 8 8) rfl ?_
    change (y34.data c M out).put w 11 ((1 <<< x.t)*(1 <<< x.t)) = _
    rw [Data.put_of_fits f35,set_v]
  let y36 := {y35 with rv := (c.r%((1 <<< x.t)*(1 <<< x.t)))}
  have s6 : Next w program (y35.atPC c M out 36) (y36.atPC c M out 37) := by
    refine step_op (s := y35.atPC c M out 36) (o := .bin .mod 12 6 11) rfl ?_
    change (y35.data c M out).put w 12 (c.r%((1 <<< x.t)*(1 <<< x.t))) = _
    rw [Data.put_of_fits f36,set_rv]
  let y37 := {y36 with j := 0}
  have s7 : Next w program (y36.atPC c M out 37) (y37.atPC c M out 38) := by
    refine step_op (s := y36.atPC c M out 37) (o := .copy 13 0) rfl ?_
    exact congrArg some (set_j c M out y36 _)
  exact .cons rfl s0 (.cons rfl s1 (.cons rfl s2 (
    .cons rfl s3 (.cons rfl s4 (.cons rfl s5 (
    .cons rfl s6 (.cons rfl s7 .done)))))))

theorem planDone (x : Bank)
    (h30 : x.i = c.L) :
    Quiet w c M out 30 x 67 x 1 := by
  have s0 : Next w program (x.atPC c M out 30) (x.atPC c M out 67) := by
    unfold Next
    rw [step_branch (c := .eq 7 5) (t := 67) rfl,
      if_pos (show (Cond.eq 7 5).Holds (x.atPC c M out 30).data from h30)]
    rfl
  exact .cons rfl s0 .done

theorem levelDone (x : Bank)
    (h38 : x.j = c.H) :
    Quiet w c M out 38 x 30 x 1 := by
  have s0 : Next w program (x.atPC c M out 38) (x.atPC c M out 30) := by
    unfold Next
    rw [step_branch (c := .eq 13 4) (t := 30) rfl,
      if_pos (show (Cond.eq 13 4).Holds (x.atPC c M out 38).data from h38)]
    rfl
  exact .cons rfl s0 .done

theorem intervalStart (x : Bank)
    (h38 : ¬ (x.j = c.H)) :
    Quiet w c M out 38 x 42 {x with a := x.j, d := 0, s := 0} 4 := by
  have s0 : Next w program (x.atPC c M out 38) (x.atPC c M out 39) := by
    unfold Next
    rw [step_branch (c := .eq 13 4) (t := 30) rfl,
      if_neg (show ¬(Cond.eq 13 4).Holds (x.atPC c M out 38).data from h38)]
    rfl
  let y39 := {x with a := x.j}
  have s1 : Next w program (x.atPC c M out 39) (y39.atPC c M out 40) := by
    refine step_op (s := x.atPC c M out 39) (o := .copy 14 13) rfl ?_
    exact congrArg some (set_a c M out x _)
  let y40 := {y39 with s := 0}
  have s2 : Next w program (y39.atPC c M out 40) (y40.atPC c M out 41) := by
    refine step_op (s := y39.atPC c M out 40) (o := .copy 16 0) rfl ?_
    exact congrArg some (set_s c M out y39 _)
  let y41 := {y40 with d := 0}
  have s3 : Next w program (y40.atPC c M out 41) (y41.atPC c M out 42) := by
    refine step_op (s := y40.atPC c M out 41) (o := .copy 15 0) rfl ?_
    exact congrArg some (set_d c M out y40 _)
  exact .cons rfl s0 (.cons rfl s1 (.cons rfl s2 (
    .cons rfl s3 .done)))

theorem intervalAdd (x : Bank)
    (f42 : Fits w (c.z+x.j)) (f44 : Fits w (x.d+M ((c.z+x.j))))
    (f45 : Fits w (x.j+1)) (f46 : Fits w ((x.j+1)%x.u))
    (h47 : ((x.j+1)%x.u) = x.ru) (f49 : Fits w ((x.j+1)-1))
    (f50 : Fits w (c.base+((x.j+1)-1))) (f52 : Fits w (x.s+M ((c.base+((x.j+1)-1))))) :
    Quiet w c M out 42 x 53 {x with j := (x.j+1), d := (x.d+M ((c.z+x.j))), s := (x.s+M ((c.base+((x.j+1)-1)))), tmp := M ((c.base+((x.j+1)-1)))} 10 := by
  let y42 := {x with tmp := (c.z+x.j)}
  have s0 : Next w program (x.atPC c M out 42) (y42.atPC c M out 43) := by
    refine step_op (s := x.atPC c M out 42) (o := .bin .add 17 3 13) rfl ?_
    change (x.data c M out).put w 17 (c.z+x.j) = _
    rw [Data.put_of_fits f42,set_tmp]
  let y43 := {y42 with tmp := M ((c.z+x.j))}
  have s1 : Next w program (y42.atPC c M out 43) (y43.atPC c M out 44) := by
    refine step_op (s := y42.atPC c M out 43) (o := .load 17 17) rfl ?_
    exact congrArg some (set_tmp c M out y42 _)
  let y44 := {y43 with d := (x.d+M ((c.z+x.j)))}
  have s2 : Next w program (y43.atPC c M out 44) (y44.atPC c M out 45) := by
    refine step_op (s := y43.atPC c M out 44) (o := .bin .add 15 15 17) rfl ?_
    change (y43.data c M out).put w 15 (x.d+M ((c.z+x.j))) = _
    rw [Data.put_of_fits f44,set_d]
  let y45 := {y44 with j := (x.j+1)}
  have s3 : Next w program (y44.atPC c M out 45) (y45.atPC c M out 46) := by
    refine step_op (s := y44.atPC c M out 45) (o := .bin .add 13 13 1) rfl ?_
    change (y44.data c M out).put w 13 (x.j+1) = _
    rw [Data.put_of_fits f45,set_j]
  let y46 := {y45 with tmp := ((x.j+1)%x.u)}
  have s4 : Next w program (y45.atPC c M out 46) (y46.atPC c M out 47) := by
    refine step_op (s := y45.atPC c M out 46) (o := .bin .mod 17 13 9) rfl ?_
    change (y45.data c M out).put w 17 ((x.j+1)%x.u) = _
    rw [Data.put_of_fits f46,set_tmp]
  have s5 : Next w program (y46.atPC c M out 47) (y46.atPC c M out 49) := by
    unfold Next
    rw [step_branch (c := .eq 17 10) (t := 49) rfl,
      if_pos (show (Cond.eq 17 10).Holds (y46.atPC c M out 47).data from h47)]
    rfl
  let y49 := {y46 with tmp := ((x.j+1)-1)}
  have s6 : Next w program (y46.atPC c M out 49) (y49.atPC c M out 50) := by
    refine step_op (s := y46.atPC c M out 49) (o := .bin .sub 17 13 1) rfl ?_
    change (y46.data c M out).put w 17 ((x.j+1)-1) = _
    rw [Data.put_of_fits f49,set_tmp]
  let y50 := {y49 with tmp := (c.base+((x.j+1)-1))}
  have s7 : Next w program (y49.atPC c M out 50) (y50.atPC c M out 51) := by
    refine step_op (s := y49.atPC c M out 50) (o := .bin .add 17 2 17) rfl ?_
    change (y49.data c M out).put w 17 (c.base+((x.j+1)-1)) = _
    rw [Data.put_of_fits f50,set_tmp]
  let y51 := {y50 with tmp := M ((c.base+((x.j+1)-1)))}
  have s8 : Next w program (y50.atPC c M out 51) (y51.atPC c M out 52) := by
    refine step_op (s := y50.atPC c M out 51) (o := .load 17 17) rfl ?_
    exact congrArg some (set_tmp c M out y50 _)
  let y52 := {y51 with s := (x.s+M ((c.base+((x.j+1)-1))))}
  have s9 : Next w program (y51.atPC c M out 52) (y52.atPC c M out 53) := by
    refine step_op (s := y51.atPC c M out 52) (o := .bin .add 16 16 17) rfl ?_
    change (y51.data c M out).put w 16 (x.s+M ((c.base+((x.j+1)-1)))) = _
    rw [Data.put_of_fits f52,set_s]
  exact .cons rfl s0 (.cons rfl s1 (.cons rfl s2 (
    .cons rfl s3 (.cons rfl s4 (.cons rfl s5 (
    .cons rfl s6 (.cons rfl s7 (.cons rfl s8 (
    .cons rfl s9 .done)))))))))

theorem intervalSkip (x : Bank)
    (f42 : Fits w (c.z+x.j)) (f44 : Fits w (x.d+M ((c.z+x.j))))
    (f45 : Fits w (x.j+1)) (f46 : Fits w ((x.j+1)%x.u))
    (h47 : ¬ (((x.j+1)%x.u) = x.ru)) :
    Quiet w c M out 42 x 53 {x with j := (x.j+1), d := (x.d+M ((c.z+x.j))), tmp := ((x.j+1)%x.u)} 7 := by
  let y42 := {x with tmp := (c.z+x.j)}
  have s0 : Next w program (x.atPC c M out 42) (y42.atPC c M out 43) := by
    refine step_op (s := x.atPC c M out 42) (o := .bin .add 17 3 13) rfl ?_
    change (x.data c M out).put w 17 (c.z+x.j) = _
    rw [Data.put_of_fits f42,set_tmp]
  let y43 := {y42 with tmp := M ((c.z+x.j))}
  have s1 : Next w program (y42.atPC c M out 43) (y43.atPC c M out 44) := by
    refine step_op (s := y42.atPC c M out 43) (o := .load 17 17) rfl ?_
    exact congrArg some (set_tmp c M out y42 _)
  let y44 := {y43 with d := (x.d+M ((c.z+x.j)))}
  have s2 : Next w program (y43.atPC c M out 44) (y44.atPC c M out 45) := by
    refine step_op (s := y43.atPC c M out 44) (o := .bin .add 15 15 17) rfl ?_
    change (y43.data c M out).put w 15 (x.d+M ((c.z+x.j))) = _
    rw [Data.put_of_fits f44,set_d]
  let y45 := {y44 with j := (x.j+1)}
  have s3 : Next w program (y44.atPC c M out 45) (y45.atPC c M out 46) := by
    refine step_op (s := y44.atPC c M out 45) (o := .bin .add 13 13 1) rfl ?_
    change (y44.data c M out).put w 13 (x.j+1) = _
    rw [Data.put_of_fits f45,set_j]
  let y46 := {y45 with tmp := ((x.j+1)%x.u)}
  have s4 : Next w program (y45.atPC c M out 46) (y46.atPC c M out 47) := by
    refine step_op (s := y45.atPC c M out 46) (o := .bin .mod 17 13 9) rfl ?_
    change (y45.data c M out).put w 17 ((x.j+1)%x.u) = _
    rw [Data.put_of_fits f46,set_tmp]
  have s5 : Next w program (y46.atPC c M out 47) (y46.atPC c M out 48) := by
    unfold Next
    rw [step_branch (c := .eq 17 10) (t := 49) rfl,
      if_neg (show ¬(Cond.eq 17 10).Holds (y46.atPC c M out 47).data from h47)]
    rfl
  have s6 : Next w program (y46.atPC c M out 48) (y46.atPC c M out 53) := by
    exact step_jump (s := y46.atPC c M out 48) (t := 53) rfl
  exact .cons rfl s0 (.cons rfl s1 (.cons rfl s2 (
    .cons rfl s3 (.cons rfl s4 (.cons rfl s5 (
    .cons rfl s6 .done))))))

theorem intervalLast (x : Bank)
    (h53 : x.j = c.H) :
    Quiet w c M out 53 x 59 x 1 := by
  have s0 : Next w program (x.atPC c M out 53) (x.atPC c M out 59) := by
    unfold Next
    rw [step_branch (c := .eq 13 4) (t := 59) rfl,
      if_pos (show (Cond.eq 13 4).Holds (x.atPC c M out 53).data from h53)]
    rfl
  exact .cons rfl s0 .done

theorem intervalMore (x : Bank)
    (h53 : ¬ (x.j = c.H)) (h54 : x.i = c.L) :
    Quiet w c M out 53 x 42 x 2 := by
  have s0 : Next w program (x.atPC c M out 53) (x.atPC c M out 54) := by
    unfold Next
    rw [step_branch (c := .eq 13 4) (t := 59) rfl,
      if_neg (show ¬(Cond.eq 13 4).Holds (x.atPC c M out 53).data from h53)]
    rfl
  have s1 : Next w program (x.atPC c M out 54) (x.atPC c M out 42) := by
    unfold Next
    rw [step_branch (c := .eq 7 5) (t := 42) rfl,
      if_pos (show (Cond.eq 7 5).Holds (x.atPC c M out 54).data from h54)]
    rfl
  exact .cons rfl s0 (.cons rfl s1 .done)

theorem intervalHit (x : Bank)
    (h53 : ¬ (x.j = c.H)) (h54 : ¬ (x.i = c.L))
    (f55 : Fits w (x.j+1)) (f56 : Fits w ((x.j+1)%x.v))
    (h57 : ((x.j+1)%x.v) = x.rv) :
    Quiet w c M out 53 x 59 {x with tmp := ((x.j+1)%x.v)} 5 := by
  have s0 : Next w program (x.atPC c M out 53) (x.atPC c M out 54) := by
    unfold Next
    rw [step_branch (c := .eq 13 4) (t := 59) rfl,
      if_neg (show ¬(Cond.eq 13 4).Holds (x.atPC c M out 53).data from h53)]
    rfl
  have s1 : Next w program (x.atPC c M out 54) (x.atPC c M out 55) := by
    unfold Next
    rw [step_branch (c := .eq 7 5) (t := 42) rfl,
      if_neg (show ¬(Cond.eq 7 5).Holds (x.atPC c M out 54).data from h54)]
    rfl
  let y55 := {x with tmp := (x.j+1)}
  have s2 : Next w program (x.atPC c M out 55) (y55.atPC c M out 56) := by
    refine step_op (s := x.atPC c M out 55) (o := .bin .add 17 13 1) rfl ?_
    change (x.data c M out).put w 17 (x.j+1) = _
    rw [Data.put_of_fits f55,set_tmp]
  let y56 := {y55 with tmp := ((x.j+1)%x.v)}
  have s3 : Next w program (y55.atPC c M out 56) (y56.atPC c M out 57) := by
    refine step_op (s := y55.atPC c M out 56) (o := .bin .mod 17 17 11) rfl ?_
    change (y55.data c M out).put w 17 ((x.j+1)%x.v) = _
    rw [Data.put_of_fits f56,set_tmp]
  have s4 : Next w program (y56.atPC c M out 57) (y56.atPC c M out 59) := by
    unfold Next
    rw [step_branch (c := .eq 17 12) (t := 59) rfl,
      if_pos (show (Cond.eq 17 12).Holds (y56.atPC c M out 57).data from h57)]
    rfl
  exact .cons rfl s0 (.cons rfl s1 (.cons rfl s2 (
    .cons rfl s3 (.cons rfl s4 .done))))

theorem intervalMiss (x : Bank)
    (h53 : ¬ (x.j = c.H)) (h54 : ¬ (x.i = c.L))
    (f55 : Fits w (x.j+1)) (f56 : Fits w ((x.j+1)%x.v))
    (h57 : ¬ (((x.j+1)%x.v) = x.rv)) :
    Quiet w c M out 53 x 42 {x with tmp := ((x.j+1)%x.v)} 6 := by
  have s0 : Next w program (x.atPC c M out 53) (x.atPC c M out 54) := by
    unfold Next
    rw [step_branch (c := .eq 13 4) (t := 59) rfl,
      if_neg (show ¬(Cond.eq 13 4).Holds (x.atPC c M out 53).data from h53)]
    rfl
  have s1 : Next w program (x.atPC c M out 54) (x.atPC c M out 55) := by
    unfold Next
    rw [step_branch (c := .eq 7 5) (t := 42) rfl,
      if_neg (show ¬(Cond.eq 7 5).Holds (x.atPC c M out 54).data from h54)]
    rfl
  let y55 := {x with tmp := (x.j+1)}
  have s2 : Next w program (x.atPC c M out 55) (y55.atPC c M out 56) := by
    refine step_op (s := x.atPC c M out 55) (o := .bin .add 17 13 1) rfl ?_
    change (x.data c M out).put w 17 (x.j+1) = _
    rw [Data.put_of_fits f55,set_tmp]
  let y56 := {y55 with tmp := ((x.j+1)%x.v)}
  have s3 : Next w program (y55.atPC c M out 56) (y56.atPC c M out 57) := by
    refine step_op (s := y55.atPC c M out 56) (o := .bin .mod 17 17 11) rfl ?_
    change (y55.data c M out).put w 17 ((x.j+1)%x.v) = _
    rw [Data.put_of_fits f56,set_tmp]
  have s4 : Next w program (y56.atPC c M out 57) (y56.atPC c M out 58) := by
    unfold Next
    rw [step_branch (c := .eq 17 12) (t := 59) rfl,
      if_neg (show ¬(Cond.eq 17 12).Holds (y56.atPC c M out 57).data from h57)]
    rfl
  have s5 : Next w program (y56.atPC c M out 58) (y56.atPC c M out 42) := by
    exact step_jump (s := y56.atPC c M out 58) (t := 42) rfl
  exact .cons rfl s0 (.cons rfl s1 (.cons rfl s2 (
    .cons rfl s3 (.cons rfl s4 (.cons rfl s5 .done)))))

theorem firstTest (x : Bank)
    (h59 : x.a = 0) :
    Quiet w c M out 59 x 62 x 1 := by
  have s0 : Next w program (x.atPC c M out 59) (x.atPC c M out 62) := by
    unfold Next
    rw [step_branch (c := .eq 14 0) (t := 62) rfl,
      if_pos (show (Cond.eq 14 0).Holds (x.atPC c M out 59).data from h59)]
    rfl
  exact .cons rfl s0 .done

theorem optionTest (x : Bank)
    (h59 : ¬ (x.a = 0)) :
    Quiet w c M out 59 x 60 x 1 := by
  have s0 : Next w program (x.atPC c M out 59) (x.atPC c M out 60) := by
    unfold Next
    rw [step_branch (c := .eq 14 0) (t := 62) rfl,
      if_neg (show ¬(Cond.eq 14 0).Holds (x.atPC c M out 59).data from h59)]
    rfl
  exact .cons rfl s0 .done

theorem optionNext (x : Bank) :
    Quiet w c M out 61 x 63 x 1 := by
  have s0 : Next w program (x.atPC c M out 61) (x.atPC c M out 63) := by
    exact step_jump (s := x.atPC c M out 61) (t := 63) rfl
  exact .cons rfl s0 .done

theorem slotDone (x : Bank)
    (h63 : x.s = 0) :
    Quiet w c M out 63 x 38 x 1 := by
  have s0 : Next w program (x.atPC c M out 63) (x.atPC c M out 38) := by
    unfold Next
    rw [step_branch (c := .eq 16 0) (t := 38) rfl,
      if_pos (show (Cond.eq 16 0).Holds (x.atPC c M out 63).data from h63)]
    rfl
  exact .cons rfl s0 .done

theorem slotMore (x : Bank)
    (h63 : ¬ (x.s = 0)) :
    Quiet w c M out 63 x 64 x 1 := by
  have s0 : Next w program (x.atPC c M out 63) (x.atPC c M out 64) := by
    unfold Next
    rw [step_branch (c := .eq 16 0) (t := 38) rfl,
      if_neg (show ¬(Cond.eq 16 0).Holds (x.atPC c M out 63).data from h63)]
    rfl
  exact .cons rfl s0 .done

theorem slotNext (x : Bank)
    (f65 : Fits w (x.s-1)) :
    Quiet w c M out 65 x 63 {x with s := (x.s-1)} 2 := by
  let y65 := {x with s := (x.s-1)}
  have s0 : Next w program (x.atPC c M out 65) (y65.atPC c M out 66) := by
    refine step_op (s := x.atPC c M out 65) (o := .bin .sub 16 16 1) rfl ?_
    change (x.data c M out).put w 16 (x.s-1) = _
    rw [Data.put_of_fits f65,set_s]
  have s1 : Next w program (y65.atPC c M out 66) (y65.atPC c M out 63) := by
    exact step_jump (s := y65.atPC c M out 66) (t := 63) rfl
  exact .cons rfl s0 (.cons rfl s1 .done)

end DFVS.Flat.RowControl
