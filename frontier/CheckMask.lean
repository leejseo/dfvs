import Slots

/-!
# Testing a cardinality bound and a forbidden mask in one scan

The diagonal records are read from right to left. Register 7 counts the
vertices in the first mask and register 8 stays one precisely until a
vertex in both masks has been seen. There are no stores.
-/
namespace DFVS.Flat.CheckMask
open Cslib.WordRAM
open Slots (Words GraphAt BankAt)
open Indexed (Mask Code diff one)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {M : Mem} {X W : Mask V}
  {w q i e j A B k c x y l : ℕ}

/-- Registers 0 and 1 supply zero and two. Registers 2 and 3 delimit
the unread prefix, 4 and 5 hold the mask bases, and 6 is the budget. -/
def program : Program .standard 11 := [
  .branch (.eq 2 3) 11, .op (.bin .sub 3 3 1),
  .op (.load 10 3),
  .op (.bin .add 9 10 4), .op (.load 9 9),
  .op (.bin .add 10 10 5), .op (.load 10 10),
  .op (.bin .add 7 7 9), .op (.bin .and 10 10 9),
  .op (.bin .sub 8 8 10), .jump 0,
  .branch (.lt 6 7) 13, .halt 8, .halt 0]

theorem fixed : program.length = 14 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  A : ℕ
  B : ℕ
  k : ℕ
  count : ℕ
  good : ℕ
  x : ℕ
  y : ℕ

def Bank.data (b : Bank) : Data 11 :=
  ⟨![0,2,b.i,b.e,b.A,b.B,b.k,b.count,b.good,b.x,b.y],b.mem⟩

def entry (M : Mem) (d : Indexed.Data V) (q A B k : ℕ) : State 11 :=
  ⟨0,(Bank.mk M (8*q) (8*q+2*d.vs.length) A B k 0 1 0 0).data⟩

abbrev Run (w pc : ℕ) (b : Bank) (pc' : ℕ) (b' : Bank) (l : ℕ) :=
  Runs w program ⟨pc,b.data⟩ ⟨pc',b'.data⟩ l

private def Bank.put (b : Bank) (r : Fin 11) (v : ℕ) : Bank :=
  match r.val with
  | 3 => {b with e := v}
  | 7 => {b with count := v}
  | 8 => {b with good := v}
  | 9 => {b with x := v}
  | 10 => {b with y := v}
  | _ => b

private theorem Bank.set (b : Bank) (r : Fin 11) (v : ℕ) (h : r.val = 3 ∨ 7 ≤ r.val) :
    b.data.set r v = (b.put r v).data := by
  apply Data.ext
  · funext u
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) h) | (fin_cases u <;> rfl)
  · fin_cases r <;> rfl

variable {b b' : Bank} {pc pc' : ℕ}

private theorem calcWord (op : BinOp) (r a u : Fin 11) (v : ℕ)
    (hp : program[pc]? = some (.op (.bin op r a u))) (hr : r.val = 3 ∨ 7 ≤ r.val)
    (hv : op.eval (b.data.regs a) (b.data.regs u) = v) (hw : Fits w v)
    (rest : Run w (pc+1) (b.put r v) pc' b' l) : Run w pc b pc' b' (l+1) := by
  refine rest.head _ _ _ _ (step_op (s := ⟨pc,b.data⟩) hp ?_)
  rw [Op.eval_bin,hv,Data.put_of_fits hw,Bank.set _ _ _ hr]

private theorem load (r a : Fin 11) (v : ℕ)
    (hp : program[pc]? = some (.op (.load r a))) (hr : 7 ≤ r.val)
    (hv : b.mem (b.data.regs a) = v) (rest : Run w (pc+1) (b.put r v) pc' b' l) :
    Run w pc b pc' b' (l+1) := by
  refine rest.head _ _ _ _ (step_op (s := ⟨pc,b.data⟩) hp ?_)
  change some (b.data.set r (b.mem (b.data.regs a))) = _
  rw [hv,Bank.set _ _ _ (.inr hr)]

private theorem bit (h : Fits w 1) (u : Bool) : Fits w u.toNat :=
  h.of_le (by cases u <;> decide)

private theorem visit (u v z : Bool) (hi : i ≤ e) (h : M e = j)
    (hX : M (j+A) = u.toNat) (hW : M (j+B) = v.toNat)
    (he : Fits w e) (hA : Fits w (j+A)) (hB : Fits w (j+B))
    (hc : Fits w (c+1)) (k x y : ℕ) :
    Run w 0 ⟨M,i,e+2,A,B,k,c,z.toNat,x,y⟩ 0
      ⟨M,i,e,A,B,k,c+u.toNat,((!u || !v) && z).toNat,u.toNat,(u && v).toNat⟩ 11 := by
  let b := Bank.mk M i (e+2) A B k c z.toNat x y
  have h1 : Fits w 1 := hc.of_le (by omega)
  have hu : Fits w (c+u.toNat) := hc.of_le (by cases u <;> simp)
  have ha : BinOp.and.eval v.toNat u.toNat = (u && v).toNat := by
    cases u <;> cases v <;> rfl
  have hs : BinOp.sub.eval z.toNat (u && v).toNat = ((!u || !v) && z).toNat := by
    cases u <;> cases v <;> cases z <;> rfl
  refine .head _ ⟨1,b.data⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (s := ⟨0,b.data⟩) (c := .eq 2 3) (t := 11) rfl,
      if_neg (show ¬(Cond.eq 2 3).Holds b.data from show i ≠ e+2 by omega)]
  refine calcWord .sub 3 3 1 e rfl (by decide) (Nat.add_sub_cancel e 2) he ?_
  refine load 10 3 j rfl (by decide) h ?_
  refine calcWord .add 9 10 4 (j+A) rfl (by decide) rfl hA ?_
  refine load 9 9 u.toNat rfl (by decide) hX ?_
  refine calcWord .add 10 10 5 (j+B) rfl (by decide) rfl hB ?_
  refine load 10 10 v.toNat rfl (by decide) hW ?_
  refine calcWord .add 7 7 9 (c+u.toNat) rfl (by decide) rfl hu ?_
  refine calcWord .and 10 10 9 (u && v).toNat rfl (by decide) ha (bit h1 _) ?_
  refine calcWord .sub 8 8 10 ((!u || !v) && z).toNat rfl (by decide) hs (bit h1 _) ?_
  exact .single (step_jump (t := 0) rfl)

def clear (X W : Mask V) (vs : List V) : Bool :=
  vs.foldr (fun v z => (!X v || !W v) && z) true

theorem clear_eq (d : Indexed.Data V) (X W : Mask V) :
    clear X W d.vs = (d.subset X (diff one W)).val := by
  simp only [Indexed.Data.subset,Code.val_back,clear,diff,one,Bool.true_and]

private theorem scan (hn : Keys.Names key q) (hX : BankAt M key X A) (hW : BankAt M key W B)
    (wA : Fits w (A+q)) (wB : Fits w (B+q)) (k : ℕ)
    (vs : List V) (hi : i ≤ j) (he : Fits w (j+2*vs.length))
    (hg : Block.HoldsList j (Induce.words key (Induce.diag vs)) M) :
    ∃ x y, Run w 0 ⟨M,i,j+2*vs.length,A,B,k,0,1,0,0⟩ 0
      ⟨M,i,j,A,B,k,(vs.filter X).length,(clear X W vs).toNat,x,y⟩ (11*vs.length) := by
  induction vs generalizing j with
  | nil => exact ⟨0,0,.refl _⟩
  | cons v vs ih =>
    obtain ⟨hk,_,tail⟩ := (Block.holdsList_cons_iff.mp hg).imp_right Block.holdsList_cons_iff.mp
    rw [List.length_cons,Nat.mul_succ,show j+(2*vs.length+2) = j+2+2*vs.length by omega]
      at he ⊢
    obtain ⟨x,y,rest⟩ := ih (j := j+2) (by omega) he tail
    have hkey := hn.lt v
    have hc : Fits w ((vs.filter X).length+1) :=
      he.of_le (by have := List.length_filter_le X vs; omega)
    have ht := visit (X v) (W v) (clear X W vs) hi hk (hX v) (hW v)
      (he.of_le (by omega)) (wA.of_le (by omega)) (wB.of_le (by omega)) hc k x y
    have len : ((v::vs).filter X).length = (vs.filter X).length + (X v).toNat := by
      cases h : X v <;> simp [h]
    rw [len,Nat.mul_succ]
    exact ⟨_,_,rest.trans ht⟩

def cost (d : Indexed.Data V) := 11*d.vs.length+3

theorem cost_le (d : Indexed.Data V) : cost d ≤ 20*d.vs.length+5 := by
  unfold cost
  omega

theorem time_le (d : Indexed.Data V) (X W : Mask V) :
    cost d ≤ 3*((d.card X).time + (d.subset X (diff one W)).time) := by
  rw [cost,Indexed.Data.time_card,Indexed.Data.time_subset]
  omega

def answer (d : Indexed.Data V) (X W : Mask V) (k : ℕ) : Bool :=
  decide ((d.card X).val ≤ k) && (d.subset X (diff one W)).val

theorem answer_iff (d : Indexed.Data V) (X W : Mask V) (k : ℕ) :
    answer d X W k = true ↔
      (d.card X).val ≤ k ∧ (d.subset X (diff one W)).val = true := by
  simp [answer]

private theorem finish (b : Bank) (h : b.i = b.e) :
    ∃ pc, Run w 0 b pc b 2 ∧ step w program ⟨pc,b.data⟩ =
      .halt (if b.k < b.count then 0 else b.good) := by
  have stop : Next w program ⟨0,b.data⟩ ⟨11,b.data⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 11) rfl,if_pos (show (Cond.eq 2 3).Holds b.data from h)]
  by_cases hi : b.k < b.count
  · rw [if_pos hi]
    refine ⟨13,.head _ _ _ _ stop (.single ?_),step_halt (i := 0) rfl⟩
    unfold Next
    rw [step_branch (c := .lt 6 7) (t := 13) rfl,if_pos (show (Cond.lt 6 7).Holds b.data from hi)]
  · rw [if_neg hi]
    refine ⟨12,.head _ _ _ _ stop (.single ?_),step_halt (i := 8) rfl⟩
    unfold Next
    rw [step_branch (c := .lt 6 7) (t := 13) rfl,if_neg (show ¬(Cond.lt 6 7).Holds b.data from hi)]

structure Checked (w q A B k : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (X W : Mask V) : Prop where
  initial : (entry M d q A B k).data.Bounded w
  trace : ∃ y : State 11, Runs w program (entry M d q A B k) y (11*d.vs.length+2) ∧
    y.data.mem = M ∧ y.data.regs 7 = (d.card X).val ∧
    y.data.regs 8 = (d.subset X (diff one W)).val.toNat ∧
    step w program y = .halt (answer d X W k).toNat
  halt : run w program (cost d) (entry M d q A B k) =
    some ((answer d X W k).toNat,cost d)

theorem Checked.bounded (h : Checked w q A B k M key d X W) {s : State 11}
    (go : Runs w program (entry M d q A B k) s l) : s.data.Bounded w :=
  go.bounded h.initial

theorem Checked.accepts (h : Checked w q A B k M key d X W) :
    run w program (cost d) (entry M d q A B k) = some (1,cost d) ↔
      (d.card X).val ≤ k ∧ (d.subset X (diff one W)).val = true := by
  rw [h.halt,← answer_iff]
  cases answer d X W k <;> simp

/-- The two mask arrays may have any bases, including the same base,
provided their bits agree with the specified masks at all live keys. -/
theorem execute (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (hm : Words w M) (hg : GraphAt M key d (8*q))
    (hX : BankAt M key X A) (hW : BankAt M key W B)
    (wA : Fits w (A+q)) (wB : Fits w (B+q)) (hw : Fits w (8*q+2*d.vs.length)) :
    Checked w q A B k M key d X W := by
  unfold Indexed.Data.vol at hv
  have hb : (entry M d q A B k).data.Bounded w := by
    have hi : Fits w (8*q) := hw.of_le (by omega)
    have ha : Fits w A := wA.of_le (by omega)
    have hb : Fits w B := wB.of_le (by omega)
    have hc : Fits w k := hw.of_le (by omega)
    have ho : Fits w 1 := hw.of_le (by omega)
    have ht : Fits w 2 := hw.of_le (by omega)
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> first | exact fits_zero _ | exact hi | exact hw | exact ha | exact hb | exact hc | exact ho | exact ht
  obtain ⟨x,y,go⟩ := scan hn hX hW wA wB k d.vs le_rfl hw hg.diagonal
  rw [← d.val_card X,clear_eq] at go
  let b := Bank.mk M (8*q) (8*q) A B k (d.card X).val
    (d.subset X (diff one W)).val.toNat x y
  obtain ⟨pc,done,stop⟩ := finish (w := w) b rfl
  have val : (if b.k < b.count then 0 else b.good) = (answer d X W k).toNat := by
    by_cases h : k < (d.card X).val
    · simp [b,answer,h,Nat.not_le.mpr h]
    · simp [b,answer,h,Nat.le_of_not_gt h]
  rw [val] at stop
  have tr : Runs w program (entry M d q A B k) ⟨pc,b.data⟩ (11*d.vs.length+2) :=
    go.trans done
  exact ⟨hb,⟨_,tr,rfl,rfl,rfl,stop⟩,(Executes.of_runs tr (Executes.halt stop)).run_eq⟩

theorem executeSlots (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (hm : Words (Slots.width q) M) (hg : GraphAt M key d (8*q))
    (hX : BankAt M key X A) (hW : BankAt M key W B)
    (wA : A+q ≤ 14*q) (wB : B+q ≤ 14*q) :
    Checked (Slots.width q) q A B k M key d X W := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw : Fits (Slots.width q) (14*q) :=
    (Slots.room hq (i := 0) (by omega)).of_le (Nat.le_add_right _ _)
  exact execute hn hv hk hm hg hX hW (hw.of_le wA) (hw.of_le wB)
    (hw.of_le (by unfold Indexed.Data.vol at hv; omega))

private theorem next_mem {s t : State 11} (h : Next w program s t) :
    t.data.mem = s.data.mem := by
  unfold Next step at h
  split at h
  · cases h
  · next op hop =>
    split at h
    · next d hd =>
      cases h
      cases op with
      | const u v =>
        obtain ⟨_,rfl⟩ := Data.put_eq_some.mp hd
        rfl
      | alu =>
        obtain ⟨v,_,_,rfl⟩ := Op.eval_alu_eq_some.mp hd
        rfl
      | load | copy => cases hd; rfl
      | store a b =>
        have : Instr.op (.store a b) ∈ program := List.mem_of_getElem? hop
        simp [program,Op.bin] at this
    · cases h
  all_goals cases h <;> rfl

/-- Memory is unchanged at every intermediate state. -/
theorem memory {s t : State 11} (h : Runs w program s t l) : t.data.mem = s.data.mem := by
  induction h with
  | refl => rfl
  | tail _ _ _ _ hstep ih => exact (next_mem hstep).trans ih

end DFVS.Flat.CheckMask
