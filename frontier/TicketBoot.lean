import TicketController

/-! # Calculating all bank addresses and both copies of the outer digits -/
namespace DFVS.Flat.TicketBoot
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words)

def program : Program .standard 18 := [
  .op (.bin .add 16 7 1), .op (.bin .mul 17 16 16), .op (.bin .mul 16 16 17),
  .op (.bin .mul 13 15 16), .op (.bin .add 10 9 13), .op (.bin .add 11 10 13),
  .op (.bin .add 12 11 7), .op (.bin .shiftLeft 16 1 7), .op (.bin .sub 16 16 1),
  .op (.store 0 16), .op (.store 2 16), .op (.bin .add 17 7 8),
  .op (.bin .shiftLeft 17 1 17), .op (.bin .sub 17 17 1), .op (.store 1 17),
  .op (.store 14 17)]

structure Bank where
  mem : Mem
  h : ℕ
  b : ℕ
  d : ℕ
  u : ℕ
  v : ℕ
  C : ℕ
  a : ℕ
  y : ℕ

def Bank.data (x : Bank) : Data 18 :=
  ⟨![0,1,2,4,2,2,0,x.h,x.b,4,x.d,x.u,x.v,x.C,3,16,x.a,x.y],x.mem⟩

def Bank.atPC (x : Bank) (p : ℕ) : State 18 := ⟨p,x.data⟩

def entry (M : Mem) (h b : ℕ) : Bank := ⟨M,h,b,0,0,0,0,0,0⟩

abbrev Run (w p : ℕ) (a : Bank) (q : ℕ) (b : Bank) (t : ℕ) :=
  Runs w program (a.atPC p) (b.atPC q) t

variable {h b w : ℕ} {M N P : Mem}

theorem set_d (x : Bank) (y : ℕ) :
    x.data.set 10 y = ({x with d := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_u (x : Bank) (y : ℕ) :
    x.data.set 11 y = ({x with u := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_v (x : Bank) (y : ℕ) :
    x.data.set 12 y = ({x with v := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_C (x : Bank) (y : ℕ) :
    x.data.set 13 y = ({x with C := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_a (x : Bank) (y : ℕ) :
    x.data.set 16 y = ({x with a := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_y (x : Bank) (y : ℕ) :
    x.data.set 17 y = ({x with y := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem compute (x : Bank)
    (f0 : Fits w (x.h+1)) (f1 : Fits w ((x.h+1)*(x.h+1)))
    (f2 : Fits w ((x.h+1)*((x.h+1)*(x.h+1)))) (f3 : Fits w (16*((x.h+1)*((x.h+1)*(x.h+1)))))
    (f4 : Fits w (4+(16*((x.h+1)*((x.h+1)*(x.h+1)))))) (f5 : Fits w ((4+(16*((x.h+1)*((x.h+1)*(x.h+1)))))+(16*((x.h+1)*((x.h+1)*(x.h+1))))))
    (f6 : Fits w (((4+(16*((x.h+1)*((x.h+1)*(x.h+1)))))+(16*((x.h+1)*((x.h+1)*(x.h+1)))))+x.h)) :
    Run w 0 x 7 {x with d := (4+(16*((x.h+1)*((x.h+1)*(x.h+1))))), u := ((4+(16*((x.h+1)*((x.h+1)*(x.h+1)))))+(16*((x.h+1)*((x.h+1)*(x.h+1))))), v := (((4+(16*((x.h+1)*((x.h+1)*(x.h+1)))))+(16*((x.h+1)*((x.h+1)*(x.h+1)))))+x.h), C := (16*((x.h+1)*((x.h+1)*(x.h+1)))), a := ((x.h+1)*((x.h+1)*(x.h+1))), y := ((x.h+1)*(x.h+1))} 7 := by
  let y0 := {x with a := (x.h+1)}
  have s0 : Next w program (x.atPC 0) (y0.atPC 1) := by
    refine step_op (s := x.atPC 0) (o := .bin .add 16 7 1) rfl ?_
    change x.data.put w 16 (x.h+1) = _
    rw [Data.put_of_fits f0,set_a]
  let y1 := {y0 with y := ((x.h+1)*(x.h+1))}
  have s1 : Next w program (y0.atPC 1) (y1.atPC 2) := by
    refine step_op (s := y0.atPC 1) (o := .bin .mul 17 16 16) rfl ?_
    change y0.data.put w 17 ((x.h+1)*(x.h+1)) = _
    rw [Data.put_of_fits f1,set_y]
  let y2 := {y1 with a := ((x.h+1)*((x.h+1)*(x.h+1)))}
  have s2 : Next w program (y1.atPC 2) (y2.atPC 3) := by
    refine step_op (s := y1.atPC 2) (o := .bin .mul 16 16 17) rfl ?_
    change y1.data.put w 16 ((x.h+1)*((x.h+1)*(x.h+1))) = _
    rw [Data.put_of_fits f2,set_a]
  let y3 := {y2 with C := (16*((x.h+1)*((x.h+1)*(x.h+1))))}
  have s3 : Next w program (y2.atPC 3) (y3.atPC 4) := by
    refine step_op (s := y2.atPC 3) (o := .bin .mul 13 15 16) rfl ?_
    change y2.data.put w 13 (16*((x.h+1)*((x.h+1)*(x.h+1)))) = _
    rw [Data.put_of_fits f3,set_C]
  let y4 := {y3 with d := (4+(16*((x.h+1)*((x.h+1)*(x.h+1)))))}
  have s4 : Next w program (y3.atPC 4) (y4.atPC 5) := by
    refine step_op (s := y3.atPC 4) (o := .bin .add 10 9 13) rfl ?_
    change y3.data.put w 10 (4+(16*((x.h+1)*((x.h+1)*(x.h+1))))) = _
    rw [Data.put_of_fits f4,set_d]
  let y5 := {y4 with u := ((4+(16*((x.h+1)*((x.h+1)*(x.h+1)))))+(16*((x.h+1)*((x.h+1)*(x.h+1)))))}
  have s5 : Next w program (y4.atPC 5) (y5.atPC 6) := by
    refine step_op (s := y4.atPC 5) (o := .bin .add 11 10 13) rfl ?_
    change y4.data.put w 11 ((4+(16*((x.h+1)*((x.h+1)*(x.h+1)))))+(16*((x.h+1)*((x.h+1)*(x.h+1))))) = _
    rw [Data.put_of_fits f5,set_u]
  let y6 := {y5 with v := (((4+(16*((x.h+1)*((x.h+1)*(x.h+1)))))+(16*((x.h+1)*((x.h+1)*(x.h+1)))))+x.h)}
  have s6 : Next w program (y5.atPC 6) (y6.atPC 7) := by
    refine step_op (s := y5.atPC 6) (o := .bin .add 12 11 7) rfl ?_
    change y5.data.put w 12 (((4+(16*((x.h+1)*((x.h+1)*(x.h+1)))))+(16*((x.h+1)*((x.h+1)*(x.h+1)))))+x.h) = _
    rw [Data.put_of_fits f6,set_v]
  exact .head _ _ _ _ s0 (.head _ _ _ _ s1 (.head _ _ _ _ s2 (
    .head _ _ _ _ s3 (.head _ _ _ _ s4 (.head _ _ _ _ s5 (
    .single s6))))))

theorem digits (x : Bank)
    (f7 : Fits w (1 <<< x.h)) (f8 : Fits w ((1 <<< x.h)-1))
    (f11 : Fits w (x.h+x.b)) (f12 : Fits w (1 <<< (x.h+x.b)))
    (f13 : Fits w ((1 <<< (x.h+x.b))-1)) :
    Run w 7 x 16 {x with a := ((1 <<< x.h)-1), y := ((1 <<< (x.h+x.b))-1), mem := Function.update (Function.update (Function.update (Function.update (x.mem) 0 ((1 <<< x.h)-1)) 2 ((1 <<< x.h)-1)) 1 ((1 <<< (x.h+x.b))-1)) 3 ((1 <<< (x.h+x.b))-1)} 9 := by
  let y7 := {x with a := (1 <<< x.h)}
  have s0 : Next w program (x.atPC 7) (y7.atPC 8) := by
    refine step_op (s := x.atPC 7) (o := .bin .shiftLeft 16 1 7) rfl ?_
    change x.data.put w 16 (1 <<< x.h) = _
    rw [Data.put_of_fits f7,set_a]
  let y8 := {y7 with a := ((1 <<< x.h)-1)}
  have s1 : Next w program (y7.atPC 8) (y8.atPC 9) := by
    refine step_op (s := y7.atPC 8) (o := .bin .sub 16 16 1) rfl ?_
    change y7.data.put w 16 ((1 <<< x.h)-1) = _
    rw [Data.put_of_fits f8,set_a]
  let y9 := {y8 with mem := Function.update (x.mem) 0 ((1 <<< x.h)-1)}
  have s2 : Next w program (y8.atPC 9) (y9.atPC 10) := by
    exact step_op (s := y8.atPC 9) (o := .store 0 16) rfl rfl
  let y10 := {y9 with mem := Function.update (Function.update (x.mem) 0 ((1 <<< x.h)-1)) 2 ((1 <<< x.h)-1)}
  have s3 : Next w program (y9.atPC 10) (y10.atPC 11) := by
    exact step_op (s := y9.atPC 10) (o := .store 2 16) rfl rfl
  let y11 := {y10 with y := (x.h+x.b)}
  have s4 : Next w program (y10.atPC 11) (y11.atPC 12) := by
    refine step_op (s := y10.atPC 11) (o := .bin .add 17 7 8) rfl ?_
    change y10.data.put w 17 (x.h+x.b) = _
    rw [Data.put_of_fits f11,set_y]
  let y12 := {y11 with y := (1 <<< (x.h+x.b))}
  have s5 : Next w program (y11.atPC 12) (y12.atPC 13) := by
    refine step_op (s := y11.atPC 12) (o := .bin .shiftLeft 17 1 17) rfl ?_
    change y11.data.put w 17 (1 <<< (x.h+x.b)) = _
    rw [Data.put_of_fits f12,set_y]
  let y13 := {y12 with y := ((1 <<< (x.h+x.b))-1)}
  have s6 : Next w program (y12.atPC 13) (y13.atPC 14) := by
    refine step_op (s := y12.atPC 13) (o := .bin .sub 17 17 1) rfl ?_
    change y12.data.put w 17 ((1 <<< (x.h+x.b))-1) = _
    rw [Data.put_of_fits f13,set_y]
  let y14 := {y13 with mem := Function.update (Function.update (Function.update (x.mem) 0 ((1 <<< x.h)-1)) 2 ((1 <<< x.h)-1)) 1 ((1 <<< (x.h+x.b))-1)}
  have s7 : Next w program (y13.atPC 14) (y14.atPC 15) := by
    exact step_op (s := y13.atPC 14) (o := .store 1 17) rfl rfl
  let y15 := {y14 with mem := Function.update (Function.update (Function.update (Function.update (x.mem) 0 ((1 <<< x.h)-1)) 2 ((1 <<< x.h)-1)) 1 ((1 <<< (x.h+x.b))-1)) 3 ((1 <<< (x.h+x.b))-1)}
  have s8 : Next w program (y14.atPC 15) (y15.atPC 16) := by
    exact step_op (s := y14.atPC 15) (o := .store 14 17) rfl rfl
  exact .head _ _ _ _ s0 (.head _ _ _ _ s1 (.head _ _ _ _ s2 (
    .head _ _ _ _ s3 (.head _ _ _ _ s4 (.head _ _ _ _ s5 (
    .head _ _ _ _ s6 (.head _ _ _ _ s7 (.single s8))))))))

open TicketLoop (top cells)
open TicketDigits (outerDigits)

def installed (M : Mem) (h b : ℕ) : Mem :=
  Function.update (Function.update
    (Function.update (Function.update M 0 (2^h-1)) 2 (2^h-1)) 1 (2^(h+b)-1)) 3 (2^(h+b)-1)

def ready (M : Mem) (h b : ℕ) : Bank :=
  ⟨M,h,b,TicketLoop.data 0 h,top 0 h,top 0 h+h,cells h,2^h-1,2^(h+b)-1⟩

theorem installed_eq (init : OuterInit.Initialized w 0 h b M P)
    (cp : Copy.Copied w P N 0 2 (outerDigits h b).maxima) :
    installed M h b = N := by
  have hs := cp.source
  have ht := cp.written.held
  rw [TicketDigits.outer_maxima,Block.holdsList_cons_iff,Block.holdsList_cons_iff] at hs ht
  funext i
  by_cases hi : i < 4
  · interval_cases i
    · exact hs.1.symm
    · exact hs.2.1.symm
    · exact ht.1.symm
    · exact ht.2.1.symm
  have hc : N i = M i := by
    have len : (outerDigits h b).maxima.length = 2 := rfl
    exact (cp.written.away i (.inr (by omega))).trans (init.records.away i (.inr (by omega)))
  unfold installed
  rw [hc,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
    Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

theorem bounded (hm : Words w M) (hw : RamTicket.wordBits h b+2 ≤ w) :
    (entry M h b).data.Bounded w := by
  have f : Fits w 16 := (show 16 < 2^6 by decide).trans_le (Nat.pow_le_pow_right
    (by decide) (by unfold RamTicket.wordBits at hw; omega))
  have wh : RamTicket.wordBits h b ≤ w := by omega
  have a := RadixStep.small wh (show h ≤ h+b+3 by omega)
  have b' := RadixStep.small wh (show b ≤ h+b+3 by omega)
  refine ⟨?_,hm⟩
  intro i
  fin_cases i <;> first | exact a | exact b' | apply f.of_le; simp [entry,Bank.data]

theorem run (hw : TicketLoop.width h b ≤ w) :
    Run w 0 (entry M h b) 16 (ready (installed M h b) h b) 16 := by
  have room := (ParsedLoop.room h b).mono hw
  have hf : Fits w (top 0 h+h) := room.of_le (by unfold ParsedLoop.limit; omega)
  have hc := hf.of_le (show cells h ≤ top 0 h+h by unfold top; omega)
  have he : cells h = 16*((h+1)*((h+1)*(h+1))) := by unfold cells; ring
  have f₀ : Fits w (h+1) := room.of_le (by unfold ParsedLoop.limit; omega)
  have f₁ : Fits w ((h+1)*(h+1)) := hc.of_le (by
    rw [he]; exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos h)).trans
      (Nat.le_mul_of_pos_left _ (by decide)))
  have f₂ : Fits w ((h+1)*((h+1)*(h+1))) :=
    hc.of_le (by rw [he]; exact Nat.le_mul_of_pos_left _ (by decide))
  have f₃ := hf.of_le (show 4+cells h ≤ top 0 h+h by unfold top TicketLoop.data; omega)
  have f₄ := hf.of_le (Nat.le_add_right (top 0 h) h)
  unfold top TicketLoop.data at hf f₄
  rw [he] at hc f₃ f₄ hf
  let a : Bank := ⟨M,h,b,TicketLoop.data 0 h,top 0 h,top 0 h+h,cells h,
    (h+1)*((h+1)*(h+1)),(h+1)*(h+1)⟩
  have first : Run w 0 (entry M h b) 7 a 7 := by
    unfold a top TicketLoop.data
    rw [he]
    exact compute _ f₀ f₁ f₂ hc f₃ f₄ hf
  have wh : RamTicket.wordBits h b ≤ w := by unfold TicketLoop.width at hw; omega
  have f : Fits w (2^(h+b)) := RadixStep.scalar wh (by omega)
  have f' : Fits w (2^h) := RadixStep.scalar wh (by omega)
  have f'' := f
  rw [← RadixStep.power_value] at f f'
  have last := digits a f' (f'.of_le (Nat.sub_le _ _)) (f''.of_le Nat.lt_two_pow_self.le)
    f (f.of_le (Nat.sub_le _ _))
  simp only [a,RadixStep.power_value] at last
  exact first.trans last

end DFVS.Flat.TicketBoot
