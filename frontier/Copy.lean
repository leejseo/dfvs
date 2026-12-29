import Induce

/-!
# Copying a contiguous block between disjoint addresses

Source and destination are intervals in one memory. Either interval
can precede the other. The loop reads a word before writing it and
halts with the first free destination address.
-/

namespace DFVS.Flat.Copy
open Cslib.WordRAM Induce
open Relation.RelatesInSteps

/-- Registers 2 and 4 are the read and write cursors. Register 3 is
the source limit and register 5 holds the last word read. -/
def program : Program .standard 6 := [
  .branch (.eq 2 3) 6,
  .op (.load 5 2),
  .op (.store 4 5),
  .op (.bin .add 2 2 1),
  .op (.bin .add 4 4 1),
  .jump 0,
  .halt 4]

theorem fixed : program.length = 7 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  j : ℕ
  x : ℕ

def Bank.data (b : Bank) : Data 6 := ⟨![0,1,b.i,b.e,b.j,b.x],b.mem⟩

def entry (M : Mem) (i j len : ℕ) : Bank := ⟨M,i,i+len,j,0⟩

private theorem Bank.set_i (b : Bank) (v : ℕ) :
    b.data.set 2 v = ({b with i := v} : Bank).data := by
  apply Data.ext
  · funext u; fin_cases u <;> rfl
  rfl

private theorem Bank.set_j (b : Bank) (v : ℕ) :
    b.data.set 4 v = ({b with j := v} : Bank).data := by
  apply Data.ext
  · funext u; fin_cases u <;> rfl
  rfl

private theorem Bank.set_x (b : Bank) (v : ℕ) :
    b.data.set 5 v = ({b with x := v} : Bank).data := by
  apply Data.ext
  · funext u; fin_cases u <;> rfl
  rfl

abbrev Run (w pc : ℕ) (x : Bank) (q : ℕ) (y : Bank) (steps : ℕ) :=
  Runs w program ⟨pc,x.data⟩ ⟨q,y.data⟩ steps

variable {w i j e x t len : ℕ} {M N : Mem} {xs : List ℕ}

private theorem stop (b : Bank) (he : b.i = b.e) : Run w 0 b 6 b 1 := by
  refine head _ _ _ _ ?_ (.refl _)
  unfold Next
  rw [step_branch (c := .eq 2 3) (t := 6) rfl,if_pos (show (Cond.eq 2 3).Holds b.data from he)]

private theorem iteration (b : Bank) (ne : b.i ≠ b.e) (hi : Fits w (b.i+1))
    (hj : Fits w (b.j+1)) (hx : b.mem b.i = x) :
    Run w 0 b 0 ⟨Function.update b.mem b.j x,b.i+1,b.e,b.j+1,x⟩ 6 := by
  let a := {b with x := x}
  let c := {a with mem := Function.update b.mem b.j x}
  let d := {c with i := b.i+1}
  let f := {d with j := b.j+1}
  refine head _ ⟨1,b.data⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 2 3) (t := 6) rfl,if_neg (show ¬ (Cond.eq 2 3).Holds b.data from ne)]
  refine head _ ⟨2,a.data⟩ _ _ ?_ ?_
  · unfold Next
    refine step_op (s := ⟨1,b.data⟩) (o := .load 5 2) rfl ?_
    change some (b.data.set 5 (b.mem b.i)) = some a.data
    rw [hx,Bank.set_x]
  refine head _ ⟨3,c.data⟩ _ _ ?_ ?_
  · unfold Next
    exact step_op (s := ⟨2,a.data⟩) (o := .store 4 5) rfl rfl
  refine head _ ⟨4,d.data⟩ _ _ ?_ ?_
  · unfold Next
    refine step_op (s := ⟨3,c.data⟩) (o := .bin .add 2 2 1) rfl ?_
    change c.data.put w 2 (b.i+1) = some d.data
    rw [Data.put_of_fits hi,Bank.set_i]
  refine head _ ⟨5,f.data⟩ _ _ ?_ ?_
  · unfold Next
    refine step_op (s := ⟨4,d.data⟩) (o := .bin .add 4 4 1) rfl ?_
    change d.data.put w 4 (b.j+1) = some f.data
    rw [Data.put_of_fits hj,Bank.set_j]
  refine head _ _ _ _ ?_ (.refl _)
  exact step_jump (s := ⟨5,f.data⟩) (t := 0) rfl

private theorem single (M : Mem) (j a : ℕ) : Writes M j [a] (Function.update M j a) := by
  constructor
  · rw [Block.holdsList_cons_iff]
    exact ⟨Function.update_self ..,Block.holdsList_nil _ _⟩
  intro z hz
  change z < j ∨ j+1 ≤ z at hz
  exact Function.update_of_ne (by omega) _ _

/-- An iteration may overwrite only the head of the remaining destination.
The two tails are again disjoint, regardless of the order of the intervals. -/
private theorem loop (hr : Block.HoldsList i xs M)
    (sep : i+xs.length ≤ j ∨ j+xs.length ≤ i)
    (hi : Fits w (i+xs.length)) (hj : Fits w (j+xs.length)) (x : ℕ) :
    ∃ N y, Writes M j xs N ∧
      Run w 0 ⟨M,i,i+xs.length,j,x⟩ 6
        ⟨N,i+xs.length,i+xs.length,j+xs.length,y⟩ (6*xs.length+1) := by
  induction xs generalizing M i j x with
  | nil =>
    exact ⟨M,x,⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩,stop _ rfl⟩
  | cons a xs ih =>
    obtain ⟨hm,ht⟩ := Block.holdsList_cons_iff.mp hr
    simp only [List.length_cons] at sep hi hj ⊢
    let P := Function.update M j a
    have ht' : Block.HoldsList (i+1) xs P :=
      ht.frame (fun z hl hu => Function.update_of_ne (by omega) _ _)
    have he : i+1+xs.length = i+(xs.length+1) := by omega
    have hf : j+1+xs.length = j+(xs.length+1) := by omega
    obtain ⟨N,y,hw,hs⟩ := ih (j := j+1) ht' (by omega) (by rwa [he]) (by rwa [hf]) a
    rw [he,hf] at hs
    have hstep := iteration (w := w) ⟨M,i,i+(xs.length+1),j,x⟩
      (by simp) (hi.of_le (by simp)) (hj.of_le (by simp)) hm
    refine ⟨N,y,(single M j a).append hw,?_⟩
    rw [show 6*(xs.length+1)+1 = 6+(6*xs.length+1) by omega]
    exact hstep.trans hs

structure Copied (w : ℕ) (M N : Mem) (i j : ℕ) (xs : List ℕ) : Prop where
  written : Writes M j xs N
  source : Block.HoldsList i xs N
  input : Block.HoldsList i xs M
  trace : ∃ y, Run w 0 (entry M i j xs.length) 6
    ⟨N,i+xs.length,i+xs.length,j+xs.length,y⟩ (6*xs.length+1)

theorem copy (hr : Block.HoldsList i xs M)
    (sep : i+xs.length ≤ j ∨ j+xs.length ≤ i)
    (hi : Fits w (i+xs.length)) (hj : Fits w (j+xs.length)) :
    ∃ N, Copied w M N i j xs := by
  obtain ⟨N,y,hw,go⟩ := loop hr sep hi hj 0
  exact ⟨N,hw,hr.frame (fun z hl hu => hw.away z (by omega)),hr,y,go⟩

theorem Copied.halt (h : Copied w M N i j xs) :
    run w program (6*xs.length+2) ⟨0,(entry M i j xs.length).data⟩ =
      some (j+xs.length,6*xs.length+2) := by
  obtain ⟨y,go⟩ := h.trace
  let b : Bank := ⟨N,i+xs.length,i+xs.length,j+xs.length,y⟩
  have hh : step w program ⟨6,b.data⟩ = .halt (j+xs.length) :=
    step_halt (s := ⟨6,b.data⟩) (i := 4) rfl
  exact (Executes.of_runs go (Executes.halt hh)).run_eq

theorem Copied.get (h : Copied w M N i j xs) (k : ℕ) (hk : k < xs.length) :
    N (j+k) = M (i+k) := (h.written.held.get k hk).trans (h.input.get k hk).symm

theorem Copied.fits (h : Copied w M N i j xs) (hm : ∀ z, Fits w (M z))
    (_ho : Fits w 1) : ∀ z, Fits w (N z) := by
  intro z
  by_cases hz : z < j ∨ j+xs.length ≤ z
  · rw [h.written.away _ hz]
    exact hm _
  have he := h.get (z-j) (by omega)
  rw [Nat.add_sub_cancel' (by omega : j ≤ z)] at he
  rw [he]
  exact hm _

theorem bounded (hm : ∀ z, Fits w (M z)) (ho : Fits w 1)
    (hi : Fits w (i+len)) (hj : Fits w (j+len))
    {s : State 6} (h : Runs w program ⟨0,(entry M i j len).data⟩ s t) :
    s.data.Bounded w := by
  apply h.bounded
  have h₁ : Fits w i := hi.of_le (Nat.le_add_right _ _)
  have h₂ : Fits w j := hj.of_le (Nat.le_add_right _ _)
  refine ⟨?_,hm⟩
  intro r
  fin_cases r <;> first | exact fits_zero w | exact ho | exact h₁ | exact hi | exact h₂

end DFVS.Flat.Copy
