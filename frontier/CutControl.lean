import CutFeed

/-!
# A word-RAM controller for the path to a minimum side

The first query starts at port 11 and children at 12. For a
nonterminal side enter the boundary and pivot scan at port 13.
The controller computes the branch bit and the next path ticket.
-/
namespace DFVS.Flat.CutControl
open Cslib.WordRAM
open Slots (width)
open CutLoad (Mode Path Query)
open Induce (Mem)
open Indexed (Mask zero)
open CutPath (selected includeSide exclude)

def program : Program .standard 12 := [
  .jump 11, .branch (.eq 11 0) 9, .branch (.eq 8 0) 10, .op (.bin .mod 10 9 2),
  .jump 13, .branch (.eq 11 0) 10, .op (.bin .div 9 9 2), .op (.bin .sub 8 8 1),
  .jump 12, .halt 0, .halt 1]

theorem fixed : program.length = 11 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def port : Mode → ℕ | .child => 12 | _ => 11

def extra (r : Mode) : ℕ := match r with | .child => 0 | _ => 8

structure Config where
  q : ℕ
  n : ℕ
  m : ℕ
  p : ℕ
  gate : Bool

structure Bank where
  mem : Mem
  left : ℕ
  j : ℕ
  bit : ℕ
  ok : ℕ

def Bank.data (b : Bank) (a : Config) : Data 12 :=
  ⟨![0,1,2,a.q,a.n,a.m,a.p,a.gate.toNat,b.left,b.j,b.bit,b.ok],b.mem⟩

def pc (a : Config) (i : ℕ) (b : Bank) : State 12 := ⟨i,b.data a⟩

abbrev Run (w : ℕ) (a : Config) (i : ℕ) (x : Bank) (k : ℕ) (y : Bank) (t : ℕ) :=
  Runs w program (pc a i x) (pc a k y) t

variable {w l j v t u i k : ℕ} {a : Config} {x : Bank} {M N : Mem}

theorem fail (h : x.ok = 0) : Run w a 1 x 9 x 1 := by
  refine .single ?_
  unfold Next pc
  rw [step_branch (c := .eq 11 0) (t := 9) rfl,if_pos (show (Cond.eq 11 0).Holds (x.data a) from h)]

theorem pass (h : x.ok = 1) : Run w a 1 x 2 x 1 := by
  refine .single ?_
  unfold Next pc
  rw [step_branch (c := .eq 11 0) (t := 9) rfl,
    if_neg (show ¬(Cond.eq 11 0).Holds (x.data a) from show x.ok ≠ 0 by omega)]

theorem leaf (h : x.left = 0) : Run w a 2 x 10 x 1 := by
  refine .single ?_
  unfold Next pc
  rw [step_branch (c := .eq 8 0) (t := 10) rfl,if_pos (show (Cond.eq 8 0).Holds (x.data a) from h)]

theorem test (h : x.left ≠ 0) (hw : Fits w 2) :
    Run w a 2 x 13 {x with bit := x.j%2} 3 := by
  let y := {x with bit := x.j%2}
  refine .head _ (pc a 3 x) _ _ ?_ (.head _ (pc a 4 y) _ _ ?_
    (.single (step_jump (s := pc a 4 y) (t := 13) rfl)))
  · unfold Next pc
    rw [step_branch (c := .eq 8 0) (t := 10) rfl,if_neg (show ¬(Cond.eq 8 0).Holds (x.data a) from h)]
  · refine step_op (s := pc a 3 x) (o := .bin .mod 10 9 2) rfl ?_
    change Data.put w (x.data a) 10 (x.j%2) = _
    rw [Data.put_of_fits (hw.of_le (by omega))]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext i; fin_cases i <;> rfl

theorem stop (h : x.ok = 0) : Run w a 5 x 10 x 1 := by
  refine .single ?_
  unfold Next pc
  rw [step_branch (c := .eq 11 0) (t := 10) rfl,if_pos (show (Cond.eq 11 0).Holds (x.data a) from h)]

theorem descend (h : x.ok = 1) (hj : Fits w x.j) (hl : Fits w x.left) :
    Run w a 5 x 12 {x with left := x.left-1, j := x.j/2} 4 := by
  let y := {x with j := x.j/2}
  let z := {y with left := x.left-1}
  refine .head _ (pc a 6 x) _ _ ?_ (.head _ (pc a 7 y) _ _ ?_ (.head _ (pc a 8 z) _ _ ?_
    (.single (step_jump (s := pc a 8 z) (t := 12) rfl))))
  · unfold Next pc
    rw [step_branch (c := .eq 11 0) (t := 10) rfl,
      if_neg (show ¬(Cond.eq 11 0).Holds (x.data a) from show x.ok ≠ 0 by omega)]
  · refine step_op (s := pc a 6 x) (o := .bin .div 9 9 2) rfl ?_
    change Data.put w (x.data a) 9 (x.j/2) = _
    rw [Data.put_of_fits (hj.of_le (by omega))]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext i; fin_cases i <;> rfl
  · refine step_op (s := pc a 7 y) (o := .bin .sub 8 8 1) rfl ?_
    change Data.put w (y.data a) 8 (x.left-1) = _
    rw [Data.put_of_fits (hl.of_le (by omega))]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext i; fin_cases i <;> rfl

variable {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {d : Indexed.Data V}
    {W S T U I D : Mask V} {r : Mode}

def queryFee (d : Indexed.Data V) (W S T U : Mask V) (p : ℕ) (I D : Mask V) (r : Mode) :=
  FarSide.charge d W S T U p I D - NetMasks.cost d + CutLoad.cost d r

theorem queryFee_le (d : Indexed.Data V) (W S T U : Mask V) (p : ℕ) (I D : Mask V) (r : Mode) :
    queryFee d W S T U p I D r + 8 ≤
      (CutPath.query d W S T U p I D).ram + CutLoad.excess d r + extra r := by
  have h : NetMasks.cost d ≤ FarSide.charge d W S T U p I D := by
    rw [FarSide.charge,FlowFee.charge,NetBuild.cost]
    omega
  rw [queryFee,CutPath.query]
  cases r <;> simp only [CutLoad.cost,CutLoad.excess,extra,NetMasks.cost,Publish.cost] at * <;> omega

inductive Trace (w : ℕ) (a : Config) (key : V → ℕ) (d : Indexed.Data V)
    (W S T U : Mask V) : ℕ → Bank → ℕ → Bank → ℕ → Prop where
  | run {i k t : ℕ} {x y : Bank} (go : Run w a i x k y t) : Trace w a key d W S T U i x k y t
  | query {x : Bank} {N : Mem} {I D : Mask V} {r : Mode}
      (first : r = .cut → a.gate = false) (gate : r = .gate → a.gate = true)
      (go : Query a.q x.mem N key d W S T U a.p I D r) :
      Trace w a key d W S T U (port r) x 1
        {x with mem := N, ok := (d.query W S T U a.p I D).val.isSome.toNat}
        (queryFee d W S T U a.p I D r)
  | inspect {x : Bank} {N : Mem} {A D : Mask V}
      (bit : x.bit = x.j%2) (go : CutPath.Inspected a.q x.mem N key d A D x.j) :
      Trace w a key d W S T U 13 x 5
        {x with mem := N, ok := (selected d A D).isSome.toNat} (CutPath.scan d A D).ram
  | seq {i j k n m : ℕ} {x y z : Bank} (l : Trace w a key d W S T U i x j y n)
      (r : Trace w a key d W S T U j y k z m) : Trace w a key d W S T U i x k z (n+m)

def exitPC (o : Option (Mask V)) : ℕ := if o.isSome then 10 else 9

def Result (w : ℕ) (a : Config) (key : V → ℕ) (d : Indexed.Data V) (W S T U : Mask V)
    (i : ℕ) (x : Bank) (N : Mem) (o : Option (Mask V)) (charge : ℕ) :=
  ∃ y n, Trace w a key d W S T U i x (exitPC o) y n ∧ y.mem = N ∧
    step w program (pc a (exitPC o) y) = .halt o.isSome.toNat ∧ n+1 ≤ charge

theorem go_query (h : Query a.q M N key d W S T U a.p I D r)
    (first : r = .cut → a.gate = false) (gate : r = .gate → a.gate = true) (l j v t : ℕ) :
    Trace w a key d W S T U (port r) ⟨M,l,j,v,t⟩ 1
      ⟨N,l,j,v,(d.query W S T U a.p I D).val.isSome.toNat⟩ (queryFee d W S T U a.p I D r) :=
  .query first gate h

end DFVS.Flat.CutControl
