import TicketSupply
import TicketPort

/-!
# Executing the nested ticket countdowns

The two outer digits, the two rows for the current profile and the
seven-register counter use a single scratch memory. Parsing and the
computation of the current maxima supply inputs at ports. At the
innermost visit the transaction consumes the ticket whose digits are
in memory and passes its result to the next visit.
-/
namespace DFVS.Flat.TicketLoop
open RamTicket TicketDigits
open Cslib.WordRAM (Block Program State Next Executes run step_branch step_halt)
open Slots (Words WritesIn)
open Induce (Mem)
open Indexed (Code)

variable {S α : Type} {h b w i : ℕ} {M N : Mem} {u v : S}
    {step : S → Branch h b → S → Prop}

def cells (h : ℕ) := 16*(h+1)^3
def data (i h : ℕ) := i+4+cells h
def top (i h : ℕ) := data i h + cells h

/-- The parser supplies its presence bit. Only the positive return
opens a ticket row. -/
def gate : Program .standard 2 := [.branch (.eq 0 1) 2,.halt 1,.halt 0]
def input (M : Mem) (x : Bool) : State 2 := ⟨0,⟨![0,x.toNat],M⟩⟩

theorem fixed : gate.length = 3 ∧ gate.IsRandFree ∧ ¬gate.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [gate,Cslib.WordRAM.Program.IsRandFree,Cslib.WordRAM.Instr.IsRandFree,
    Cslib.WordRAM.Program.ReadsWidth,Cslib.WordRAM.Instr.ReadsWidth]

theorem gate_result (hm : Words w M) (ho : Cslib.WordRAM.Fits w 1) (x : Bool) :
    (input M x).data.Bounded w ∧ run w gate 2 (input M x) = some (x.toNat,2) := by
  constructor
  · refine ⟨?_,hm⟩
    intro r
    fin_cases r
    · exact Cslib.WordRAM.fits_zero _
    exact ho.of_le (Bool.toNat_le _)
  cases x with
  | false =>
    have go : Next w gate (input M false) ⟨2,(input M false).data⟩ := by
      unfold Next
      rw [step_branch (c := .eq 0 1) (t := 2) rfl,if_pos (by rfl)]
    exact (Executes.of_runs (.single go) (Executes.halt (step_halt (i := 0) rfl))).run_eq
  | true =>
    have go : Next w gate (input M true) ⟨1,(input M true).data⟩ := by
      unfold Next
      rw [step_branch (c := .eq 0 1) (t := 2) rfl,
        if_neg (show ¬(Cslib.WordRAM.Cond.eq 0 1).Holds (input M true).data from
          (by decide : ¬(0:ℕ) = 1))]
      rfl
    exact (Executes.of_runs (.single go) (Executes.halt (step_halt (i := 1) rfl))).run_eq

def Checked (w : ℕ) (M : Mem) (x : Outer h b) (flag : Bool) : Prop :=
  let s := input M (parser x).val.isSome
  s.data.Bounded w ∧ run w gate 2 s = some (flag.toNat,2)

/-- Counter evidence before the worker transactions are attached. -/
inductive Stage (w i : ℕ) : Mem → Mem → Outer h b → Prop where
  | reject {M : Mem} {x : Outer h b} (bad : (parser x).val = none)
      (go : Checked w M x false) : Stage w i M M x
  | accept {M N : Mem} {x : Outer h b} {p : Profile h b}
      (hit : (parser x).val = some p) (go : Checked w M x true)
      (inner : MixedFeed.Done w (i+4) (data i h) (top i h) (TicketDigits.layout p).encode
        (fun P Q _ => Q = P) M N (TicketDigits.layout p).maxima (ticket p).order) :
      Stage w i M N x

private theorem fits {A : Type} {c : Index A} (u : Layout (wordBits h b) c)
    (hw : wordBits h b ≤ w) (x : ℕ) (hx : x ∈ u.maxima) : Cslib.WordRAM.Fits w x :=
  (show x < 2^wordBits h b from u.fits x hx).trans_le (Nat.pow_le_pow_right (by decide) hw)

theorem stage (hw : wordBits h b ≤ w) (hf : Cslib.WordRAM.Fits w (top i h))
    (hm : Words w M) (x : Outer h b) :
    ∃ N, Stage w i M N x ∧ Words w N ∧ WritesIn M N (i+4) (top i h) := by
  have ho := hf.of_le (show 1 ≤ top i h by unfold top data; omega)
  have test := gate_result hm ho (parser x).val.isSome
  cases he : (parser x).val with
  | none =>
    have gateRun : Checked w M x false := by
      unfold Checked
      rw [he] at test ⊢
      exact test
    exact ⟨M,.reject he gateRun,hm,fun _ _ => rfl⟩
  | some p =>
    have gateRun : Checked w M x true := by
      unfold Checked
      rw [he] at test ⊢
      exact test
    let L := TicketDigits.layout p
    have len : L.maxima.length ≤ cells h := cells_le p
    have high : data i h+L.maxima.length ≤ top i h := Nat.add_le_add_left len _
    obtain ⟨N,t⟩ := MixedFeed.execute (i := i+4) (d := data i h)
      (act := fun P Q (_ : p.Ticket) => Q = P) hm ho (hf.of_le high)
      (Nat.add_le_add_left len _) (fits L hw) high
      (fun M _ h _ => ⟨M,rfl,h,fun _ _ => rfl⟩) _ L.order
    exact ⟨N,.accept he gateRun t,t.words,t.frame⟩

/-- On the accepted path the initial worker state enters the first
ticket. Each ticket receives the state left by its predecessor.
On rejection the worker state does not change. -/
inductive Batch (w i : ℕ) (step : S → Branch h b → S → Prop) :
    Mem → Mem → S → Outer h b → S → Prop where
  | reject {M : Mem} {x : Outer h b} {u : S} (bad : (parser x).val = none)
      (go : Checked w M x false) : Batch w i step M M u x u
  | accept {M N : Mem} {x : Outer h b} {p : Profile h b} {u v : S}
      (hit : (parser x).val = some p) (go : Checked w M x true)
      (inner : Series w (i+4) (data i h) (top i h) (TicketDigits.layout p).encode
        (fun t => [(⟨p,t⟩ : Branch h b)]) (fun P Q a t z => Q = P ∧ step a ⟨p,t⟩ z)
        M N (TicketSupply.supply p).val u (group x) v) :
      Batch w i step M N u x v

theorem attach {x : Outer h b} (tr : Stage w i M N x) (ch : Chain step u (group x) v) :
    Batch w i step M N u x v := by
  cases tr with
  | reject bad go =>
    rw [group,← parser_val,bad] at ch
    cases ch
    exact .reject bad go
  | @accept _ _ p hit go inner =>
    apply Batch.accept hit go
    rw [TicketSupply.supply_val]
    have eq : group x = (ticket p).order.flatMap (fun t => [(⟨p,t⟩ : Branch h b)]) := by
      rw [group,← parser_val,hit]
      change (ticket p).order.map (Sigma.mk p) = _
      generalize (ticket p).order = L
      induction L with
      | nil => rfl
      | cons t L ih => rw [List.map_cons,List.flatMap_cons,ih]; rfl
    rw [eq] at ch ⊢
    exact series inner (fun _ _ _ _ _ _ same c => ⟨same,c.single⟩) ch

structure Computed (w i : ℕ) (step : S → Branch h b → S → Prop) (M N : Mem)
    (u v : S) : Prop where
  words : Words w N
  frame : WritesIn M N i (top i h)
  trace : Series w i (i+2) (top i h) (outerDigits h b).encode group (Batch w i step)
    M N (outerDigits h b).maxima u (schedule h b) v

theorem execute (hw : wordBits h b ≤ w) (hf : Cslib.WordRAM.Fits w (top i h))
    (hm : Words w M) (ch : Chain step u (schedule h b) v) :
    ∃ N, Computed w i step M N u v := by
  have bound : i+4 ≤ top i h := by unfold top data; omega
  have ho := hf.of_le (show 1 ≤ top i h by omega)
  have len : (outerDigits h b).maxima.length = 2 := rfl
  have he : i+2+(outerDigits h b).maxima.length = i+4 := by omega
  obtain ⟨N,t⟩ := MixedFeed.execute (i := i) (d := i+2) (act := Stage w i)
    hm ho (hf.of_le (he.le.trans bound)) (by omega) (fits (outerDigits h b) hw)
    (he.le.trans bound) (fun _ x h _ => by rw [he]; exact stage hw hf h x) _ (outerDigits h b).order
  exact ⟨N,t.words,t.frame,series t (fun _ _ _ _ _ _ a c => attach a c) ch⟩

/-- Two extra bits on the local arithmetic width suffice for both rows
and the four outer counter cells. -/
def width (h b : ℕ) := wordBits h b + 2

theorem room (h b : ℕ) : Cslib.WordRAM.Fits (width h b) (top 0 h) := by
  have hp : (h+1)^3 ≤ 2^(h*3) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
  have hu : 2^(h*3+6) ≤ 2^(width h b) := Nat.pow_le_pow_right (by decide)
    (by unfold width wordBits; omega)
  rw [pow_add] at hu
  have hv := Nat.one_le_pow (h*3) 2 (by decide)
  unfold Cslib.WordRAM.Fits top data cells
  omega

theorem start (ch : Chain step u (schedule h b) v) :
    ∃ N, Computed (width h b) 0 step (fun _ => 0) N u v :=
  execute (Nat.le_add_right _ _) (room h b) (fun _ => Cslib.WordRAM.fits_zero _) ch

theorem charge (f : α → Branch h b → Code α) (a : α) :
    TicketCredit.overhead h b ≤
      32*((RamTicket.program h b f a).time - TicketCost.body f a (schedule h b)) :=
  TicketCredit.overhead_le f a

/-- The ordinary indexed callback gives a transaction relation on
accumulators. No worker memory or correctness hypothesis is required
for this instance. -/
theorem fold_chain (f : α → Branch h b → Code α) (a : α) (L : List (Branch h b)) :
    Chain (fun z x y => y = (f z x).val) a L (L.foldl (fun s x => (f s x).val) a) := by
  induction L generalizing a with
  | nil => exact .nil
  | cons x L ih => exact .cons rfl (ih _)

theorem program_run (f : α → Branch h b → Code α) (a : α) :
    (∃ N, Computed (width h b) 0 (fun z x y => y = (f z x).val)
      (fun _ => 0) N a (RamTicket.program h b f a).val) ∧
    TicketCredit.overhead h b + 32*TicketCost.body f a (schedule h b) ≤
      32*(RamTicket.program h b f a).time := by
  refine ⟨?_,TicketCredit.paid f a⟩
  rw [program_val]
  exact start (fold_chain f a _)

end DFVS.Flat.TicketLoop
