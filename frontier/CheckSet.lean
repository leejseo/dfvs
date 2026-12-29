import CheckCycle
import CheckMask
import DFVS.RamDisjoint

/-! # Verifying the candidate of a ticket -/
namespace DFVS.Flat.CheckSet
open Cslib.WordRAM
open Slots (Words GraphAt BankAt Keep width stride)
open Induce (Mem)
open Indexed (Mask Code)

variable {V : Type} {d : Indexed.Data V} {X W : Mask V} {M N : Mem}
  {q k A B w : ℕ} {key : V → ℕ}

def program : Program .standard 2 := [.op (.bin .and 0 0 1), .halt 0]

theorem fixed : program.length = 2 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth,
    Op.bin]

def entry (M : Mem) (x y : Bool) : State 2 := ⟨0,⟨![x.toNat,y.toNat],M⟩⟩

theorem verdict (hw : Fits w 1) (hm : Words w M) (x y : Bool) :
    (entry M x y).data.Bounded w ∧ run w program 2 (entry M x y) = some ((x && y).toNat,2) := by
  have h : Fits w (BinOp.and.eval x.toNat y.toNat) := by
    cases x <;> cases y <;> exact hw.of_le (by decide)
  have e : Next w program (entry M x y) ⟨1,(entry M x y).data.set 0
      (BinOp.and.eval x.toNat y.toNat)⟩ :=
    step_op (s := entry M x y) (o := .bin .and 0 0 1) rfl (Data.put_of_fits h)
  constructor
  · refine ⟨?_,hm⟩
    intro i
    fin_cases i <;> apply hw.of_le <;> simp [entry] <;> exact Bool.toNat_le _
  · have f : step w program ⟨1,(entry M x y).data.set 0 (BinOp.and.eval x.toNat y.toNat)⟩ =
        .halt (x && y).toNat := by
      rw [step_halt (i := 0) rfl]
      cases x <;> cases y <;> rfl
    exact (Executes.of_runs (.single e) (Executes.halt f)).run_eq

variable [Fintype V] [DecidableEq V]

def charge (d : Indexed.Data V) (X : Mask V) := CheckMask.cost d + CheckCycle.cost d X + 2

theorem agrees (d : Indexed.Data V) (W X : Mask V) (k : ℕ) :
    (d.checkSet W k X).val =
      if CheckMask.answer d X W k && (d.pivot X).val.isNone then some X else none := by
  simp only [Indexed.Data.checkSet,Code.val_bind,Bool.and_eq_true,CheckMask.answer_iff,and_assoc]
  split <;> rfl

theorem lower (d : Indexed.Data V) (W X : Mask V) (k : ℕ) :
    50*d.vs.length+9*d.es.length+44 ≤ (d.checkSet W k X).time := by
  simp only [Indexed.Data.checkSet,Code.time_bind,Indexed.Data.time_card,Indexed.Data.time_subset]
  simp only [Indexed.Data.pivot,Indexed.Data.labels,Code.time_bind,Code.time_back,
    RamScc.program,RamScc.time_programFrom,Code.time_size,Code.val_size,
    Indexed.Data.nodes_length,Indexed.Data.wires_length]
  omega

theorem charge_le (d : Indexed.Data V) (W X : Mask V) (k : ℕ) :
    charge d X ≤ 15*(d.checkSet W k X).time := by
  have := lower d W X k
  have := CheckCycle.cost_le d X
  unfold charge CheckMask.cost
  omega

structure Tested (q A B k : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (X W : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  low : Keep M N 0 (8*q)
  high : Keep M N (stride q) (42*(q*q))
  count : CheckMask.Checked (width q) q A B k M key d X W
  cycles : CheckCycle.Tested q A M N key d X
  verdict :
    let z := entry N (CheckMask.answer d X W k) (d.pivot X).val.isNone
    z.data.Bounded (width q) ∧
      run (width q) program 2 z = some ((d.checkSet W k X).val.isSome.toNat,2)

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (hx : BankAt M key X A) (hw : BankAt M key W B) (ha : A+q ≤ 8*q) (hb : Fits (width q) (B+q)) :
    ∃ N, Tested q A B k M N key d X W := by
  have w := Slots.room (q := q) (i := 1) (by unfold Indexed.Data.vol at hv; omega)
    (by unfold Indexed.Data.vol at hv; omega)
  unfold stride at w
  have a := CheckMask.execute hn hv hk hm hg hx hw (w.of_le (by omega)) hb
    (w.of_le (by unfold Indexed.Data.vol at hv; omega))
  obtain ⟨N,c⟩ := CheckCycle.execute hd hn hv hm hg hx ha
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have ho : Fits (width q) 1 := (Pivot.room hq).of_le (by omega)
  refine ⟨N,c.words,c.graph,c.low,c.high,a,c,?_⟩
  have eq : (d.checkSet W k X).val.isSome =
      (CheckMask.answer d X W k && (d.pivot X).val.isNone) := by
    rw [agrees]
    cases (CheckMask.answer d X W k && (d.pivot X).val.isNone) <;> rfl
  rw [eq]
  exact verdict ho c.words _ _

end DFVS.Flat.CheckSet
