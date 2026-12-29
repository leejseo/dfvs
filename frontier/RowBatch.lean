import RadixCharge
import RowCharge

/-! # The full row sweep at every outer counter visit

The memory at the end of the generated row is the starting memory
of the maximum-to-digit copy. No command or key list is an input.
-/
namespace DFVS.Flat.RowBatch
open Cslib.WordRAM (Block Fits run)
open Slots (Words WritesIn)
open Induce (Mem Writes)
open RadixStep (Request)
open TicketLoop (Chain Interleaved top width data)
open RamTicket
open TicketDigits (outerDigits)

variable {w h b i j e δ hi : ℕ} {M N P : Mem} {L : List Request}
  {S : Type} {step : S → Branch h b → S → Prop} {u v : S}

structure Row (w i : ℕ) (step : S → Branch h b → S → Prop) (M N : Mem)
    (u : S) (x : Outer h b) (v : S) (p : Profile h b) : Prop where
  trace :
    let R := (TicketSupply.supply p).val
    let j := i+4
    let d := data i h
    let e := d+R.length
    ∃ P Q y, RowControl.Built w j (top i h) (top i h+h) M P p ∧
      Copy.Copied w P Q j d R ∧ (Mixed.entry Q j d R.length).data.Bounded w ∧
      Interleaved w d e (d-j) (TicketDigits.layout p).encode
        (fun t => [(⟨p,t⟩ : Branch h b)]) (fun A B a t z => B = A ∧ step a ⟨p,t⟩ z)
        (Mixed.entry Q j d R.length) (Mixed.atPC 1 N d e (d-j) d y) u (group x) v
        (Mixed.ticks R) ∧
      run w Mixed.program 2 (Mixed.atPC 1 N d e (d-j) d y) = some (1,2)

inductive Batch (w i : ℕ) (step : S → Branch h b → S → Prop) :
    Mem → Mem → S → Outer h b → S → Prop where
  | skip {M P : Mem} {x : Outer h b} {u : S}
      (parse : ProfileParse.Parsed w (i+2) (top i h) (top i h+h) M P x)
      (bad : (parser x).val = none) (gate : TicketLoop.Checked w P x false) :
      Batch w i step M P u x u
  | visit {M P N : Mem} {x : Outer h b} {p : Profile h b} {u v : S}
      (parse : ProfileParse.Parsed w (i+2) (top i h) (top i h+h) M P x)
      (hit : (parser x).val = some p) (gate : TicketLoop.Checked w P x true)
      (rows : ProfileParse.Rows P (top i h) (top i h+h) p)
      (selected : ProfileScore.Selected w (top i h) P p)
      (inner : Row w i step P N u x v p) :
      Batch w i step M N u x v

theorem convert {x : Outer h b} (hw : wordBits h b ≤ w)
    (room : Fits w (ParsedLoop.limit i h b+1))
    (tr : ParsedLoop.Batch w i step M N u x v) : Batch w i step M N u x v := by
  obtain ⟨P,parse,old⟩ := tr.trace
  cases old with
  | reject bad gate => exact .skip parse bad gate
  | accept hit gate inner =>
    rename_i p
    obtain ⟨U,Q,y,feed,copy,init,walk,stop⟩ := inner.trace
    have hf : Fits w (top i h+h) := parse.initial.1 6
    have fz : Fits w (top i h+h+p.H) := room.of_le (by
      unfold ParsedLoop.limit
      have := p.ht
      omega)
    have sep : i+4+(TicketSupply.supply p).val.length ≤ top i h := by
      rw [TicketSupply.supply_val]
      have := TicketDigits.cells_le p
      unfold top data TicketLoop.cells
      omega
    have filled := RowControl.execute hw parse.words fz (Nat.le_add_right _ _) (parse.rows hit)
      sep feed.writes
    exact .visit parse hit gate (parse.rows hit)
      (ProfileScore.execute hw parse.words (hf.of_le (Nat.add_le_add_left p.ht _)) (parse.rows hit))
      ⟨U,Q,y,filled,copy,init,walk,stop⟩

structure Computed (w i : ℕ) (step : S → Branch h b → S → Prop) (M N : Mem)
    (u v : S) : Prop where
  words : Words w N
  frame : WritesIn M N i (ParsedLoop.limit i h b)
  trace :
    let R := (outerDigits h b).maxima
    ∃ P Q y, OuterInit.Initialized w i h b M P ∧ Copy.Copied w P Q i (i+2) R ∧
      (Mixed.entry Q i (i+2) 2).data.Bounded w ∧
      Interleaved w (i+2) (i+2+2) (i+2-i) (outerDigits h b).encode group (Batch w i step)
        (Mixed.entry Q i (i+2) 2) (Mixed.atPC 1 N (i+2) (i+2+2) (i+2-i) (i+2) y)
        u (schedule h b) v (Mixed.ticks R) ∧
      run w Mixed.program 2 (Mixed.atPC 1 N (i+2) (i+2+2) (i+2-i) (i+2) y) = some (1,2)

theorem upgrade (hw : wordBits h b ≤ w) (room : Fits w (ParsedLoop.limit i h b+1))
    (tr : ParsedLoop.Computed w i step M N u v) :
    Computed w i step M N u v := by
  obtain ⟨P,Q,y,feed,copy,init,loop,halt⟩ := tr.trace.trace
  exact ⟨tr.words,tr.frame,P,Q,y,OuterInit.execute hw feed,copy,init,
    RadixBatch.mapPort (convert hw room) loop,halt⟩

theorem execute (hw : wordBits h b ≤ w) (hf : Fits w (ParsedLoop.limit i h b+1))
    (hm : Words w M) (ch : Chain step u (schedule h b) v) :
    ∃ N, Computed w i step M N u v := by
  obtain ⟨N,tr⟩ := ParsedLoop.execute hw hf hm ch
  exact ⟨N,upgrade hw hf tr⟩

theorem extend (ch : Chain step u (schedule h b) v) (P : Mem) (hm : Words (width h b) P) :
    ∃ Q, Computed (width h b) 0 step P Q u v :=
  execute (Nat.le_add_right _ _) (ParsedLoop.room h b) hm ch

theorem program_run {α : Type} (f : α → Branch h b → Indexed.Code α) (a : α) (P : Mem)
    (hm : Words (width h b) P) :
    ∃ Q, Computed (width h b) 0 (fun z x y => y = (f z x).val)
      P Q a (RamTicket.program h b f a).val := by
  rw [program_val]
  exact extend (TicketLoop.fold_chain f a _) P hm

theorem search {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {q : ℕ}
    {d : Indexed.Data V} {W : Indexed.Mask V}
    (tr : TicketSearch.Computed q key d W b M N) (P : Mem)
    (hm : Words (width (d.card W).val b) P) :
    ∃ Q, Computed (width (d.card W).val b) 0
      (TicketLink.Step (h := (d.card W).val) (b := b) q key d W) P Q (M,none)
      (N,(d.disjoint W b).val) :=
  extend (TicketLink.scheduled tr) P hm

end DFVS.Flat.RowBatch
