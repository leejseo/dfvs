import TicketEnter

/-! # What the single worker position observes -/
namespace DFVS.Flat.TicketCore
open Cslib.WordRAM Relocate
open Induce (Mem)
open Slots (Words WritesIn)
open TicketLoop (top)
open TicketDigits (outerDigits)
open RamTicket (Outer parser wordBits)

variable {w h b i d e δ t : ℕ} {s z : State 7}
  {M N : Mem} {x : Outer h b} {p : Profile h b} {L : List p.Ticket}

def Held (i : ℕ) (M : Mem) (x : Outer h b) :=
  Block.HoldsList (i+2) ((outerDigits h b).encode x) M

/-- The accepted profile remains available throughout the inner enumeration. -/
structure Record (i : ℕ) (a : Data R) (p : Profile h b) : Prop where
  height : a.regs 27 = p.H
  levels_eq : a.regs 41 = levels p.H
  offset : a.regs 39 = p.r
  first : a.regs 11 = top i h
  second : a.regs 12 = top i h+h
  rows : ProfileParse.Rows a.mem (top i h) (top i h+h) p

/-- All other segments execute with the worker position disabled. -/
inductive Walk (w i : ℕ) (h b : ℕ) :
    State R → State R → List (Branch h b) → ℕ → Prop where
  | pass {s t : State R} {n : ℕ} (go : Runs w quiet s t n) : Walk w i h b s t [] n
  | call {s t : State R} {x : Outer h b} {p : Profile h b} {u : p.Ticket}
      (pc : s.pc = worker) (digits : Held i s.data.mem x) (hit : (parser x).val = some p)
      (row : Block.HoldsList (TicketLoop.data i h) ((TicketDigits.layout p).encode u) s.data.mem)
      (record : Record i s.data p) (go : Next w program s t) :
      Walk w i h b s t [⟨p,u⟩] 1
  | seq {s t u : State R} {A B : List (Branch h b)} {n k : ℕ}
      (a : Walk w i h b s t A n) (c : Walk w i h b t u B k) :
      Walk w i h b s u (A++B) (n+k)

theorem resume {s' z' : State R} (tr : Runs w quiet s' z' t) : Runs w program s' z' t := by
  induction tr with
  | refl => exact .refl _
  | tail _ _ _ _ edge ih => exact .tail _ _ _ _ ih (closed edge).2

theorem Walk.runs {s t : State R} {A : List (Branch h b)} {n : ℕ}
    (tr : Walk w i h b s t A n) : Runs w program s t n := by
  induction tr with
  | pass go => exact resume go
  | call _ _ _ _ _ go => exact .single go
  | seq _ _ ih it => exact ih.trans it

theorem keep (a : Held i M x) (lo : TicketLoop.data i h ≤ d) (y : ℕ) :
    Held i (Function.update M d y) x := by
  apply Block.HoldsList.frame a
  intro j _ hj
  have he : ((outerDigits h b).encode x).length = 2 := rfl
  unfold TicketLoop.data at lo
  exact Function.update_of_ne (by omega) _ _

theorem rowKeep (r : ProfileParse.Rows M (top i h) (top i h+h) p) (lt : d < top i h) (y : ℕ) :
    ProfileParse.Rows (Function.update M d y) (top i h) (top i h+h) p := by
  constructor
  · intro k lo hi
    rw [Function.update_of_ne (by omega),r.width _ lo hi]
  intro k lo hi
  rw [Function.update_of_ne (by omega),r.size _ lo hi]

theorem inner_walk (a : Reg 90) (hit : (parser x).val = some p)
    (tr : Mixed.Trace w (TicketLoop.data i h) e δ (TicketDigits.layout p).encode
      (fun M N _ => N = M) s z L t) (hx : Held i s.data.mem x)
    (r : ProfileParse.Rows s.data.mem (top i h) (top i h+h) p)
    (limit : e ≤ top i h) (height : a 27 = p.H) (lev : a 41 = levels p.H)
    (off : a 39 = p.r) (first : a 11 = top i h) (second : a 12 = top i h+h) :
    Held i z.data.mem x ∧ ProfileParse.Rows z.data.mem (top i h) (top i h+h) p ∧
      Walk w i h b (inside a s) (inside a z)
      (L.map (fun u => (⟨p,u⟩ : Branch h b))) t := by
  induction tr with
  | visit _ row same _ go =>
    subst_vars
    exact ⟨hx,r,.call rfl hx hit row ⟨height,lev,off,first,second,r⟩ (visit a rfl go)⟩
  | dec lo hi go =>
    exact ⟨keep hx lo _,rowKeep r (hi.trans_le limit) _,.pass (inner_run a rfl go (.inl le_rfl))⟩
  | roll lo hi go =>
    exact ⟨keep hx lo _,rowKeep r (hi.trans_le limit) _,.pass (inner_run a rfl go (.inr ⟨rfl,hi.ne⟩))⟩
  | seq _ _ a b =>
    obtain ⟨hold,mid,go⟩ := a hx r
    obtain ⟨last,rows,tr⟩ := b hold mid
    rw [List.map_append]
    exact ⟨last,rows,go.seq tr⟩

inductive Stage (w i : ℕ) : Mem → Mem → Outer h b → Prop where
  | skip {M N : Mem} {x : Outer h b}
      (bad : (parser x).val = none) (run : Prepared w i M N x) : Stage w i M N x
  | visit {M P N : Mem} {x : Outer h b} {p : Profile h b}
      (hit : (parser x).val = some p) (run : Prepared w i M P x)
      (held : Held i P x)
      (rows : ProfileParse.Rows P (top i h) (top i h+h) p)
      (tr : let d := TicketLoop.data i h
            let K := (TicketSupply.supply p).val
            let e := d+K.length
            ∃ y, (Mixed.entry P (i+4) d K.length).data.Bounded w ∧
              Mixed.Trace w d e (d-(i+4)) (TicketDigits.layout p).encode
                (fun M N _ => N = M) (Mixed.entry P (i+4) d K.length)
                (Mixed.atPC 1 N d e (d-(i+4)) d y) (RamTicket.ticket p).order (Mixed.ticks K)) :
      Stage w i M N x

theorem stage (hw : wordBits h b ≤ w) (hf : Fits w (ParsedLoop.limit i h b+1))
    (hm : Words w M) (x : Outer h b) (hx : Held i M x) :
    ∃ N, Stage w i M N x ∧ Words w N ∧ WritesIn M N (i+4) (ParsedLoop.limit i h b) := by
  obtain ⟨N,old,wn,fr⟩ := ParsedLoop.stage hw hf hm x hx
  obtain ⟨P,parse,choice⟩ := old.trace
  have room : Fits w (top i h) := hf.of_le (by unfold ParsedLoop.limit; omega)
  have lo : i+4 ≤ TicketLoop.data i h := by unfold TicketLoop.data; omega
  have hi : TicketLoop.data i h ≤ top i h := Nat.le_add_right _ _
  have hj := room.of_le (lo.trans hi)
  refine ⟨N,?_,wn,fr⟩
  cases choice with
  | reject bad _ =>
    exact .skip bad (ProfileCopy.skip (ProfileMachine.fail parse hj bad) hj (room.of_le hi) bad)
  | @accept _ _ p hit _ inner =>
    obtain ⟨U,feed,call⟩ := inner.trace
    obtain ⟨Q,y,copy,init,trace,_⟩ := call.trace
    have size : (TicketDigits.layout p).maxima.length ≤ TicketLoop.cells h :=
      TicketDigits.cells_le p
    have len := TicketSupply.supply_val p
    have sep : i+4+(TicketSupply.supply p).val.length ≤ top i h := by
      rw [len]
      unfold top TicketLoop.data
      omega
    have fz := hf.of_le (show top i h+h+p.H ≤ ParsedLoop.limit i h b+1 by
      have := p.ht; unfold ParsedLoop.limit; omega)
    have selected := ProfileScore.execute hw parse.words
      (hf.of_le (show top i h+p.H ≤ ParsedLoop.limit i h b+1 by
        have := p.ht; unfold ParsedLoop.limit; omega)) (parse.rows hit)
    have wr := feed.writes
    rw [← len] at wr copy init trace
    have built := RowControl.execute hw parse.words fz (Nat.le_add_right _ _) (parse.rows hit) sep wr
    have machine := ProfileMachine.accept parse hit selected (FuseStep.build built) hj
    have hd : TicketLoop.data i h+(TicketSupply.supply p).val.length ≤ top i h := by
      rw [len]; exact Nat.add_le_add_left size _
    have run := ProfileCopy.accept machine hit copy (room.of_le sep) (room.of_le hd)
      (hj.of_le (by omega))
    have held : Held i Q x := by
      apply Block.HoldsList.frame hx
      intro j l r
      have he : ((outerDigits h b).encode x).length = 2 := rfl
      exact (copy.written.away j (.inl (by omega))).trans
        ((wr.away j (.inl (by omega))).trans (parse.frame j (.inl (by omega))))
    have same (l : ℕ) (hl : top i h ≤ l) : Q l = P l :=
      (copy.written.away _ (.inr (by omega))).trans (wr.away _ (.inr (by omega)))
    have rows : ProfileParse.Rows Q (top i h) (top i h+h) p := by
      constructor
      · intro a lo hi
        exact (same _ (by omega)).trans ((parse.rows hit).width a lo hi)
      intro a lo hi
      exact (same _ (by omega)).trans ((parse.rows hit).size a lo hi)
    exact .visit hit run held rows ⟨y,init,trace⟩

end DFVS.Flat.TicketCore
