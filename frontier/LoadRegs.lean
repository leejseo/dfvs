import Relocate

/-! # A fixed sequence of copies and constants to enter a linked routine -/
namespace DFVS.Flat.Relocate
open Cslib.WordRAM

inductive Arg (n : ℕ) where
  | lit (a : ℕ)
  | reg (i : Fin n)

variable {n m w b i : ℕ} {Q : Code (n+m)} {a : Fin m → Arg n}

def Arg.read (x : Reg n) : Arg n → ℕ
  | .lit v => v
  | .reg i => x i

def Arg.toCmd (j : Fin m) : Arg n → Cmd (n+m)
  | .lit v => .op (.const (Fin.natAdd n j) v)
  | .reg i => .op (.copy (Fin.natAdd n j) (Fin.castAdd m i))

def setup (a : Fin m → Arg n) : Code (n+m) :=
  List.ofFn fun j => (a j).toCmd j

@[simp] theorem len (a : Fin m → Arg n) : (setup a).length = m := List.length_ofFn

def partialRegs (x : Reg n) (y : Reg m) (a : Fin m → Arg n) (i : ℕ) : Reg m :=
  fun j => if j.val < i then (a j).read x else y j

theorem partial_set (x : Reg n) (y : Reg m) (a : Fin m → Arg n) (j : Fin m) :
    Function.update (partialRegs x y a j.val) j ((a j).read x) =
      partialRegs x y a (j.val+1) := by
  funext k
  by_cases h : k = j
  · subst k; simp [partialRegs]
  rw [Function.update_of_ne h]
  unfold partialRegs
  simp only [show k.val < j.val+1 ↔ k.val < j.val by
    have := mt Fin.ext h
    omega]

def pair (x : Reg n) (y : Reg m) (M : Induce.Mem) : Data (n+m) :=
  ⟨Fin.append x y,M⟩

theorem set_right (x : Reg n) (y : Reg m) (M : Induce.Mem) (j : Fin m) (v : ℕ) :
    (pair x y M).set (Fin.natAdd n j) v = pair x (Function.update y j v) M :=
  Data.ext ((right m x).set ..) rfl

theorem setup_prefix (place : At Q b (setup a)) (x : Reg n) (y z : Reg m) (M : Induce.Mem)
    (he : ∀ j, (a j).read x = z j) (hf : ∀ j, Fits w (z j)) (hi : i ≤ m) :
    Runs w Q ⟨b,pair x y M⟩ ⟨b+i,pair x (partialRegs x y a i) M⟩ i := by
  induction i with
  | zero =>
    have e : partialRegs x y a 0 = y := by funext j; simp [partialRegs]
    rw [e]
    exact .refl _
  | succ i ih =>
    let j : Fin m := ⟨i,hi⟩
    have get : Q[b+i]? = some ((a j).toCmd j) := by
      refine place _ _ ?_
      rw [List.getElem?_eq_getElem (by rw [len]; omega)]
      unfold setup
      rw [List.getElem_ofFn]
    let X := pair x (partialRegs x y a i) M
    let X' := X.set (Fin.natAdd n j) ((a j).read x)
    have eq : X' = pair x (partialRegs x y a (i+1)) M := by
      unfold X' X
      rw [set_right]
      exact congrArg (fun z => pair x z M) (partial_set x y a j)
    have go : Next w Q ⟨b+i,X⟩ ⟨b+i+1,X'⟩ := by
      have fit := hf j
      rw [← he j] at fit
      unfold X'
      cases hh : a j with
      | lit v =>
        rw [hh] at get fit
        exact step_op (o := .const (Fin.natAdd n j) v) get (Data.put_of_fits fit)
      | reg k =>
        rw [hh] at get
        refine step_op (o := .copy (Fin.natAdd n j) (Fin.castAdd m k)) get ?_
        simp only [Op.eval_copy,X,pair,Fin.append_left,Arg.read]
    rw [← eq]
    exact .tail _ _ _ _ (ih (by omega)) go

theorem setup_run (place : At Q b (setup a)) (x : Reg n) (y z : Reg m) (M : Induce.Mem)
    (he : ∀ j, (a j).read x = z j) (hf : ∀ j, Fits w (z j)) :
    Runs w Q ⟨b,pair x y M⟩ ⟨b+m,pair x z M⟩ m := by
  have eq : partialRegs x y a m = z := by
    funext j
    simp [partialRegs,j.isLt,he]
  simpa only [eq] using setup_prefix place x y z M he hf le_rfl

end DFVS.Flat.Relocate
