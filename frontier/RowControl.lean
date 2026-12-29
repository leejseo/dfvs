import ProfileLayout
import RadixList

/-! # Scanning the parsed rows and issuing radix requests

The controller reads only the two arrays left by the parser. Five
positions invoke the scalar routine and then step the output cursor.
The remaining segments cannot cross an invocation.
-/
namespace DFVS.Flat.RowControl
open Cslib.WordRAM
open Induce (Mem)
open RadixStep (Request)

def program : Program .standard 19 := [
  -- 0. Enter the next mask level.
  .op (.bin .sub 17 5 1), .branch (.eq 7 17) 21,
  -- 2. Prepare its period and width scan.
  .op (.bin .add 7 7 1), .op (.bin .shiftLeft 8 1 8), .op (.bin .mul 9 8 8),
  .op (.bin .mod 10 6 9), .op (.copy 13 0), .op (.copy 16 0),
  -- 8. Advance a layer and test its residue.
  .branch (.eq 13 4) 18, .op (.bin .add 13 13 1), .op (.bin .mod 17 13 9),
  .branch (.eq 17 10) 13, .jump 8,
  -- 13. Add a matching width.
  .op (.bin .sub 17 13 1), .op (.bin .add 17 2 17), .op (.load 17 17),
  .op (.bin .add 16 16 17), .jump 8,
  -- 18. Issue a binomial, keep the new count.
  .op (.bin .add 18 18 1), .op (.copy 15 16), .jump 0,
  -- 21. Enter the cut loop and load the deletion size.
  .op (.copy 13 0), .branch (.eq 13 4) 28, .op (.bin .add 17 3 13),
  .op (.load 17 17),
  -- 25. Issue a cut and advance.
  .op (.bin .add 18 18 1), .op (.bin .add 13 13 1), .jump 22,
  -- 28. Begin the interval sweep or terminate.
  .op (.copy 7 0), .op (.copy 8 1), .branch (.eq 7 5) 67,
  -- 31. Prepare both periods for this level.
  .op (.bin .mul 9 8 8), .op (.bin .mod 10 6 9), .op (.bin .add 7 7 1),
  .op (.bin .shiftLeft 8 1 8), .op (.bin .mul 11 8 8), .op (.bin .mod 12 6 11),
  .op (.copy 13 0),
  -- 38. Begin an interval.
  .branch (.eq 13 4) 30, .op (.copy 14 13), .op (.copy 16 0),
  .op (.copy 15 0),
  -- 42. Add the deletion and test the width residue.
  .op (.bin .add 17 3 13), .op (.load 17 17), .op (.bin .add 15 15 17),
  .op (.bin .add 13 13 1), .op (.bin .mod 17 13 9), .branch (.eq 17 10) 49,
  .jump 53,
  -- 49. Add the width.
  .op (.bin .sub 17 13 1), .op (.bin .add 17 2 17), .op (.load 17 17),
  .op (.bin .add 16 16 17),
  -- 53. Stop at the last layer or just before the next interval.
  .branch (.eq 13 4) 59, .branch (.eq 7 5) 42, .op (.bin .add 17 13 1),
  .op (.bin .mod 17 17 11), .branch (.eq 17 12) 59, .jump 42,
  -- 59. Issue the option or the trivial coefficient.
  .branch (.eq 14 0) 62, .op (.bin .add 18 18 1), .jump 63,
  .op (.bin .add 18 18 1),
  -- 63. Issue each slot and return the output cursor.
  .branch (.eq 16 0) 38, .op (.bin .add 18 18 1), .op (.bin .sub 16 16 1),
  .jump 63, .halt 18]

theorem fixed : program.length = 68 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Cache where
  base : ℕ
  z : ℕ
  H : ℕ
  L : ℕ
  r : ℕ

structure Bank where
  i : ℕ
  t : ℕ
  u : ℕ
  ru : ℕ
  v : ℕ
  rv : ℕ
  j : ℕ
  a : ℕ
  d : ℕ
  s : ℕ
  tmp : ℕ

def Bank.data (x : Bank) (c : Cache) (M : Mem) (out : ℕ) : Data 19 :=
  ⟨![0,1,c.base,c.z,c.H,c.L,c.r,x.i,x.t,x.u,x.ru,
    x.v,x.rv,x.j,x.a,x.d,x.s,x.tmp,out],M⟩

def Bank.atPC (x : Bank) (c : Cache) (M : Mem) (out p : ℕ) : State 19 :=
  ⟨p,x.data c M out⟩

def entry (h : ℕ) : Bank := ⟨0,1,0,0,0,0,0,0,h,0,0⟩

def signal (x : Bank) : ℕ → Option Request
  | 18 => some (.pick x.d x.s)
  | 25 => some (.cut x.tmp)
  | 60 => some (.options x.d x.s)
  | 62 => some (.pick 0 0)
  | 64 => some (.slot x.i)
  | _ => none

/-- A stretch of controller instructions without a scalar invocation. -/
inductive Quiet (w : ℕ) (c : Cache) (M : Mem) (out : ℕ) :
    ℕ → Bank → ℕ → Bank → ℕ → Prop where
  | done {p : ℕ} {x : Bank} : Quiet w c M out p x p x 0
  | cons {p q l t : ℕ} {x y z : Bank}
      (sil : signal x p = none)
      (go : Next w program (x.atPC c M out p) (y.atPC c M out q))
      (tail : Quiet w c M out q y l z t) : Quiet w c M out p x l z (t+1)

variable {w h b out p q t u l : ℕ} {M : Mem} {c : Cache} {x y z : Bank}

theorem Quiet.runs (go : Quiet w c M out p x q y t) :
    Runs w program (x.atPC c M out p) (y.atPC c M out q) t := by
  induction go with
  | done => exact .refl _
  | cons _ st _ ih => exact .head _ _ _ _ st ih

variable (c : Cache) (M : Mem) (out : ℕ)

theorem set_i (x : Bank) (y : ℕ) :
    (x.data c M out).set 7 y = ({x with i := y} : Bank).data c M out := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_t (x : Bank) (y : ℕ) :
    (x.data c M out).set 8 y = ({x with t := y} : Bank).data c M out := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_u (x : Bank) (y : ℕ) :
    (x.data c M out).set 9 y = ({x with u := y} : Bank).data c M out := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_ru (x : Bank) (y : ℕ) :
    (x.data c M out).set 10 y = ({x with ru := y} : Bank).data c M out := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_v (x : Bank) (y : ℕ) :
    (x.data c M out).set 11 y = ({x with v := y} : Bank).data c M out := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_rv (x : Bank) (y : ℕ) :
    (x.data c M out).set 12 y = ({x with rv := y} : Bank).data c M out := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_j (x : Bank) (y : ℕ) :
    (x.data c M out).set 13 y = ({x with j := y} : Bank).data c M out := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_a (x : Bank) (y : ℕ) :
    (x.data c M out).set 14 y = ({x with a := y} : Bank).data c M out := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_d (x : Bank) (y : ℕ) :
    (x.data c M out).set 15 y = ({x with d := y} : Bank).data c M out := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_s (x : Bank) (y : ℕ) :
    (x.data c M out).set 16 y = ({x with s := y} : Bank).data c M out := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_tmp (x : Bank) (y : ℕ) :
    (x.data c M out).set 17 y = ({x with tmp := y} : Bank).data c M out := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem set_out (x : Bank) (y : ℕ) :
    (x.data c M out).set 18 y = x.data c M y := by
  refine Data.ext ?_ rfl
  funext j; fin_cases j <;> rfl

theorem dispatch (x : Bank) {a : Request} (sig : signal x p = some a)
    (hf : Fits w (out+1)) :
    Next w program (x.atPC c M out p) (x.atPC c M (out+1) (p+1)) := by
  have he : program[p]? = some (.op (.bin .add 18 18 1)) := by
    unfold signal at sig
    split at sig <;> first | rfl | contradiction
  refine step_op (s := x.atPC c M out p) (o := .bin .add 18 18 1) he ?_
  change (x.data c M out).put w 18 (out+1) = _
  rw [Data.put_of_fits hf,set_out]

end DFVS.Flat.RowControl
