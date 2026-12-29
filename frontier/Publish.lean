import Slots

/-! # Storing a returned mask

A port at PC 3 accepts the next answer bit in register 5. The remaining
registers, including the destination address, come from the preceding
instructions. The vertex records may name an arbitrary subset of the keys.
-/
namespace DFVS.Flat.Publish
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words BankAt WritesIn width)

def program : Program .standard 6 := [
  .branch (.eq 1 2) 6, .op (.load 4 1), .op (.bin .add 4 4 3),
  .op (.store 4 5), .op (.bin .add 1 1 0), .jump 0, .halt 0]

theorem fixed : program.length = 7 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def bank (M : Mem) (i e g a b : ℕ) : Data 6 := ⟨![2,i,e,g,a,b],M⟩

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {X : Indexed.Mask V}
  {M N : Mem} {q w i e g a b u y : ℕ}

def cost (d : Indexed.Data V) := 6*d.vs.length+2

/-- A call replaces exactly register 5, with no write to memory.
The final step is a halt. -/
inductive Trace (w : ℕ) : Data 6 → List Bool → Mem → ℕ → Prop where
  | done {x : Data 6} {N : Mem} (endp : Executes w program ⟨0,x⟩ 2 2)
      (stop : Next w program ⟨0,x⟩ ⟨6,x⟩) (mem : x.mem = N) : Trace w x [] N 2
  | more {x z r : Data 6} {N : Mem} {v : Bool} {vs : List Bool} {t : ℕ}
      (head : Runs w program ⟨0,x⟩ ⟨3,z⟩ 3)
      (fits : Fits w v.toNat)
      (save : Runs w program ⟨3,z.set 5 v.toNat⟩ ⟨0,r⟩ 3)
      (tail : Trace w r vs N t) : Trace w x (v::vs) N (6+t)

private theorem load (hi : i+2 ≤ e) (hk : M i = u) (ht : Fits w (u+g)) :
    Runs w program ⟨0,bank M i e g a b⟩ ⟨3,bank M i e g (u+g) b⟩ 3 := by
  let x := bank M i e g a b
  let z := bank M i e g u b
  have h₀ : Next w program ⟨0,x⟩ ⟨1,x⟩ := by
    unfold Next
    rw [step_branch (c := .eq 1 2) (t := 6) rfl,
      if_neg (show ¬(Cond.eq 1 2).Holds x from show i ≠ e by omega)]
  have h₁ : Next w program ⟨1,x⟩ ⟨2,z⟩ := by
    refine step_op (s := ⟨1,x⟩) (o := .load 4 1) rfl ?_
    rw [Op.eval_load]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> first | rfl | exact hk
  have h₂ : Next w program ⟨2,z⟩ ⟨3,bank M i e g (u+g) b⟩ := by
    refine step_op (s := ⟨2,z⟩) (o := .bin .add 4 4 3) rfl ?_
    change z.put w 4 (u+g) = _
    rw [Data.put_of_fits ht]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  exact .head _ _ _ _ h₀ (.head _ _ _ _ h₁ (.single h₂))

private theorem save (hi : Fits w (i+2)) :
    Runs w program ⟨3,(bank M i e g a b).set 5 y⟩
      ⟨0,bank (Function.update M a y) (i+2) e g a y⟩ 3 := by
  have eq : (bank M i e g a b).set 5 y = bank M i e g a y := by
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  rw [eq]
  let z := bank (Function.update M a y) i e g a y
  have h₀ : Next w program ⟨3,bank M i e g a y⟩ ⟨4,z⟩ :=
    step_op (s := ⟨3,bank M i e g a y⟩) (o := .store 4 5) rfl rfl
  have h₁ : Next w program ⟨4,z⟩ ⟨5,bank (Function.update M a y) (i+2) e g a y⟩ := by
    refine step_op (s := ⟨4,z⟩) (o := .bin .add 1 1 0) rfl ?_
    change z.put w 1 (i+2) = _
    rw [Data.put_of_fits hi]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  exact .head _ _ _ _ h₀ (.head _ _ _ _ h₁ (.single (step_jump (t := 0) rfl)))

private theorem scan (hn : Keys.Names key q) (hd : BankAt N key X g)
    (hw : Fits w e) (ho : Fits w 2) (vs : List V) (lo : g+q ≤ i)
    (he : i+2*vs.length = e) (hr : Block.HoldsList i (Induce.words key (Induce.diag vs)) M)
    (away : ∀ z, (∀ v ∈ vs, z ≠ key v+g) → N z = M z) :
    Trace w (bank M i e g a b) (vs.map X) N (6*vs.length+2) := by
  induction vs generalizing i M a b with
  | nil =>
    have : i = e := by simpa using he
    subst i
    let x := bank M e e g a b
    have stop : Next w program ⟨0,x⟩ ⟨6,x⟩ := by
      unfold Next
      rw [step_branch (c := .eq 1 2) (t := 6) rfl,
        if_pos (show (Cond.eq 1 2).Holds x from rfl)]
    exact .done (.head stop (.halt (step_halt (s := ⟨6,x⟩) (i := 0) rfl))) stop
      (funext fun z => (away z (by simp)).symm)
  | cons v vs ih =>
    rw [List.length_cons,Nat.mul_succ] at he
    obtain ⟨hk,_,hr⟩ :=
      (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have hv := hn.lt v
    rw [List.map_cons,List.length_cons,show 6*(vs.length+1)+2 = 6+(6*vs.length+2) by omega]
    refine .more (load (by omega) hk (hw.of_le (by omega)))
      (ho.of_le (by cases X v <;> decide)) (save (hw.of_le (by omega))) ?_
    refine ih (by omega) (by omega) (hr.frame fun z l _ => Function.update_of_ne (by omega) _ _) ?_
    intro z neq
    by_cases hz : z = key v+g
    · rw [hz,hd v,Function.update_self]
    rw [Function.update_of_ne hz]
    exact away z (by simp [hz]; exact neq)

def start (M : Mem) (d : Indexed.Data V) (q g : ℕ) :=
  bank M (8*q) (8*q+2*d.vs.length) g 0 0

structure Written (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (X : Indexed.Mask V) (g : ℕ) : Prop where
  initial : (start M d q g).Bounded (width q)
  trace : Trace (width q) (start M d q g) (d.vs.map X) N (cost d)
  result : BankAt N key X g
  frame : WritesIn M N g (g+q)
  words : Words (width q) N

theorem execute (hm : Words (width q) M) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hr : Block.HoldsList (8*q) (Induce.vertices key d) M)
    (hl : g+q ≤ 8*q) (X : Indexed.Mask V) :
    Written q M (Slots.put M g q key d X) key d X g := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw : Fits (width q) (14*q) :=
    (Slots.room hq (Nat.zero_le _)).of_le (Nat.le_add_right _ _)
  have he : Fits (width q) (8*q+2*d.vs.length) :=
    hw.of_le (by unfold Indexed.Data.vol at hv; omega)
  have ho : Fits (width q) 2 := hw.of_le (by omega)
  obtain ⟨ha,hf,hw'⟩ := Slots.put_spec hm (ho.of_le (by decide)) hd hn g X
  refine ⟨⟨?_,hm⟩,scan hn ha he ho d.vs hl rfl hr ?_,ha,hf,hw'⟩
  · intro r
    have hi : Fits (width q) (8*q) := hw.of_le (by omega)
    have hg : Fits (width q) g := hw.of_le (by omega)
    fin_cases r <;> first | exact ho | exact hi | exact he | exact hg | exact fits_zero _
  · intro z neq
    apply if_neg
    rintro ⟨lo,_,hit⟩
    obtain ⟨v,hv,hk⟩ := List.any_eq_true.mp hit
    have eq := eq_of_beq hk
    exact neq v hv (by omega)

end DFVS.Flat.Publish
