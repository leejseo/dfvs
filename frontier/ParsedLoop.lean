import ProfileParse
import TicketLink

/-!
# Running the field parser on the live counter cells

The parser writes two rows in the counter memory, after the last
possible inner digit. Its return bit is exactly the input of the batch
gate. The worker state passes through a rejected code unchanged.
-/
namespace DFVS.Flat.ParsedLoop
open RamTicket
open TicketDigits (outerDigits)
open TicketLoop (width top Chain Series)
open TicketCost (body)
open Cslib.WordRAM (Block)
open Slots (Words WritesIn)
open Induce (Mem)
open private fits from TicketLoop

variable {S α : Type} {h b w i : ℕ} {M N : Mem} {u v : S}
  {step : S → Branch h b → S → Prop}

def limit (i h b : ℕ) := (top i h + h) + (h+b)

theorem room (h b : ℕ) : Cslib.WordRAM.Fits (width h b) (limit 0 h b + 1) := by
  have hp : (h+1)^3 ≤ 2^(3*h+b) := by
    rw [pow_add,mul_comm 3 h,pow_mul]
    exact (Nat.pow_le_pow_left Nat.lt_two_pow_self 3).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have hu : 2^(3*h+b+6) ≤ 2^(width h b) := Nat.pow_le_pow_right (by decide)
    (by unfold width wordBits; omega)
  rw [pow_add] at hu
  have hv : 3*h+b < 2^(3*h+b) := Nat.lt_two_pow_self
  unfold Cslib.WordRAM.Fits limit top TicketLoop.data TicketLoop.cells
  omega

structure Stage (w i : ℕ) (M N : Mem) (x : Outer h b) : Prop where
  trace : ∃ P, ProfileParse.Parsed w (i+2) (top i h) (top i h+h) M P x ∧
    TicketLoop.Stage w i P N x

structure Batch (w i : ℕ) (step : S → Branch h b → S → Prop)
    (M N : Mem) (u : S) (x : Outer h b) (v : S) : Prop where
  trace : ∃ P, ProfileParse.Parsed w (i+2) (top i h) (top i h+h) M P x ∧
    TicketLoop.Batch w i step P N u x v

theorem Batch.rows {x : Outer h b} (t : Batch w i step M N u x v) {p : Profile h b}
    (hit : (parser x).val = some p) : ProfileParse.Rows N (top i h) (top i h+h) p := by
  obtain ⟨P,a,c⟩ := t.trace
  have ht := a.rows hit
  have keep : ∀ z, top i h ≤ z → N z = P z := by
    cases c with
    | reject => exact fun _ _ => rfl
    | accept _ _ k => exact fun z l => k.frame z (.inr l)
  constructor
  · intro k l r
    rw [keep _ (by omega),ht.width _ l r]
  · intro k l r
    rw [keep _ (by omega),ht.size _ l r]

theorem stage (hw : wordBits h b ≤ w) (hf : Cslib.WordRAM.Fits w (limit i h b + 1))
    (hm : Words w M) (x : Outer h b)
    (hx : Block.HoldsList (i+2) ((outerDigits h b).encode x) M) :
    ∃ N, Stage w i M N x ∧ Words w N ∧ WritesIn M N (i+4) (limit i h b) := by
  have lo : i+4 ≤ top i h := by unfold top TicketLoop.data; omega
  have hi : top i h ≤ limit i h b := by unfold limit; omega
  obtain ⟨P,pars⟩ := ProfileParse.execute (x := x) (i := i+2) (j := top i h) hm
    (by omega) le_rfl hf hx
  obtain ⟨N,batch,wn,fr⟩ := TicketLoop.stage (i := i) hw (hf.of_le (by omega)) pars.words x
  exact ⟨N,⟨P,pars,batch⟩,wn,(pars.frame.widen lo le_rfl).trans (fr.widen le_rfl hi)⟩

theorem attach {x : Outer h b} (st : Stage w i M N x) (ch : Chain step u (group x) v) :
    Batch w i step M N u x v := by
  obtain ⟨P,a,c⟩ := st.trace
  exact ⟨P,a,TicketLoop.attach c ch⟩

structure Computed (w i : ℕ) (step : S → Branch h b → S → Prop) (M N : Mem)
    (u v : S) : Prop where
  words : Words w N
  frame : WritesIn M N i (limit i h b)
  trace : Series w i (i+2) (limit i h b) (outerDigits h b).encode group (Batch w i step)
    M N (outerDigits h b).maxima u (schedule h b) v

theorem execute (hw : wordBits h b ≤ w) (hf : Cslib.WordRAM.Fits w (limit i h b + 1))
    (hm : Words w M) (ch : Chain step u (schedule h b) v) :
    ∃ N, Computed w i step M N u v := by
  have bound : i+4 ≤ limit i h b := by unfold limit top TicketLoop.data; omega
  have ho := hf.of_le (show 1 ≤ limit i h b + 1 by omega)
  have len : (outerDigits h b).maxima.length = 2 := rfl
  have he : i+2+(outerDigits h b).maxima.length = i+4 := by omega
  obtain ⟨N,t⟩ := MixedFeed.execute (i := i) (d := i+2) (act := Stage w i)
    hm ho (hf.of_le (by omega)) (by omega) (fits (outerDigits h b) hw)
    (he.le.trans bound) (fun _ x h hx => by rw [he]; exact stage hw hf h x hx)
    _ (outerDigits h b).order
  exact ⟨N,t.words,t.frame,TicketLoop.series t (fun _ _ _ _ _ _ a c => attach a c) ch⟩

theorem extend (ch : Chain step u (schedule h b) v) (P : Mem) (hm : Words (width h b) P) :
    ∃ Q, Computed (width h b) 0 step P Q u v :=
  execute (Nat.le_add_right _ _) (room h b) hm ch

theorem program_run (f : α → Branch h b → Indexed.Code α) (a : α) (P : Mem)
    (hm : Words (width h b) P) :
    ∃ Q, Computed (width h b) 0 (fun z x y => y = (f z x).val)
      P Q a (RamTicket.program h b f a).val := by
  rw [program_val]
  exact extend (TicketLoop.fold_chain f a _) P hm

open private fields batch batch_val countdown from DFVS.RamTicketProgram
open private codes codes_all codes_succ from TicketCredit
open Indexed (Code)

def fee (x : Outer h b) := TicketCredit.fee x + ProfileParse.cost h b

theorem batch_charge (f : α → Branch h b → Code α) (a : α) (x : Outer h b) :
    fee x + 32*body f a (group x) ≤ 32*(batch f a x).time := by
  have hp := ProfileParse.cost_le x
  simp only [batch,Code.time_bind,parser_val,group,fee,TicketCredit.fee]
  cases (parseOuter x).1
  · simp only [Code.time_pure,body]
    omega
  next p =>
    have hc := TicketCredit.cost_le (TicketDigits.layout p).maxima
    have ht := (TicketCredit.Paid.loops (prepare p).val).time (fun z t => f z ⟨p,t⟩) a
    simp only [tickets,Code.time_bind,TicketCost.body_map]
    omega

private theorem countdown_charge (f : α → Branch h b → Code α)
    (k : ℕ) (hk : k ≤ (outer h b).limit) (a : α) :
    43*k + ((codes h b k hk).map fee).sum +
      32*body f a ((codes h b k hk).flatMap group) ≤ 32*(countdown f k hk a).time := by
  induction k generalizing a with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [countdown,Code.time_step,Code.time_bind,codes_succ,List.map_cons,List.sum_cons,
      List.flatMap_cons,TicketCost.body_append,← batch_val]
    have hc := batch_charge f a (fields h b k hk)
    have ht := ih (Nat.le_of_succ_le hk) (batch f a (fields h b k hk)).val
    omega

def overhead (h b : ℕ) :=
  MixedFeed.cost (outerDigits h b).maxima + ((outer h b).order.map fee).sum

theorem paid (f : α → Branch h b → Code α) (a : α) :
    overhead h b + 32*body f a (schedule h b) ≤ 32*(program h b f a).time := by
  have he : power (2*h+b) = (outer h b).limit := (power_eq _).trans (outer_limit h b).symm
  have ht := countdown_charge f (outer h b).limit le_rfl a
  rw [codes_all] at ht
  have ho := TicketCredit.outer_le h b
  rw [program,Code.time_step,overhead,schedule]
  simp only [he]
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {q : ℕ}
  {d : Indexed.Data V} {W : Indexed.Mask V}

theorem search (tr : TicketSearch.Computed q key d W b M N) (P : Mem)
    (hm : Words (width (d.card W).val b) P) :
    ∃ Q, Computed (width (d.card W).val b) 0
      (TicketLink.Step (h := (d.card W).val) (b := b) q key d W) P Q (M,none)
      (N,(d.disjoint W b).val) :=
  extend (TicketLink.scheduled tr) P hm

def charge (d : Indexed.Data V) (W : Indexed.Mask V) (b : ℕ) :=
  let h := (d.card W).val
  (d.disjoint W b).time - body (d.visit W) none (schedule h b) +
    overhead h b + TicketSearch.bill d W none (schedule h b)

theorem charge_le (hd : d.Valid) (W : Indexed.Mask V) (b : ℕ) :
    charge d W b ≤ 33*(d.disjoint W b).time := by
  have := paid (h := (d.card W).val) (b := b) (d.visit W) none
  have := TicketCost.paid (h := (d.card W).val) (b := b) (d.visit W) none
  have := TicketSearch.bill_le hd W none (schedule (d.card W).val b)
  simp only [charge,Indexed.Data.disjoint,Code.time_bind]
  omega

theorem total (hd : d.Valid) (W : Indexed.Mask V) (b : ℕ) :
    let h := (d.card W).val
    TicketSupply.setup h b + overhead h b + TicketSearch.bill d W none (schedule h b)
      ≤ 33*(d.disjoint W b).time := by
  apply le_trans _ (charge_le hd W b)
  have := TicketSupply.setup_paid (h := (d.card W).val) (b := b) (d.visit W) none
  simp only [charge,Indexed.Data.disjoint,Code.time_bind]
  omega

end DFVS.Flat.ParsedLoop
