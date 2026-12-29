import TicketLift

/-! # Trips from outer digits to a live inner counter or the next carry -/
namespace DFVS.Flat.TicketCore
open Cslib.WordRAM Relocate
open Induce (Mem)
open TicketLoop (data top)
open RamTicket (Outer parser)

variable {h b w i l j k : ℕ} {M N : Mem} {p : Profile h b} {x : Outer h b}

def home (M : Mem) (i j k pc : ℕ) :=
  Mixed.atPC pc M (i+2) (i+2+2) (i+2-i) j k

def frame (h b i j k : ℕ) : Reg 14 :=
  Fin.append (home (fun _ => 0) i j k 0).data.regs (saved h b i)

def active (a : Reg 14) (z : Reg 76) (r : Reg 7) (M : Mem) (pc : ℕ) : State R :=
  ⟨pc,pair (Fin.append a z) r M⟩

def begin (M : Mem) (h b i : ℕ) :=
  ProfileCopy.start M h b (i+2) (i+4) (data i h) (top i h) (top i h+h)

abbrev Prepared (w i : ℕ) (M N : Mem) (x : Outer h b) :=
  ProfileCopy.Prepared w (i+2) (i+4) (data i h) (top i h) (top i h+h) M N x

set_option maxHeartbeats 850000 in
theorem parser_args (M : Mem) (h b i j k : ℕ) :
    ∀ l, (parserArgs l).read (frame h b i j k) = (begin M h b i).data.regs l := by
  intro l
  fin_cases l <;> rfl

theorem count_args (M : Mem) (h b i j k n : ℕ) (z : Reg 76) (he : z 74 = data i h+n) :
    ∀ l, (counterArgs l).read (Fin.append (frame h b i j k) z) =
      (Mixed.entry M (i+4) (data i h) n).data.regs l := by
  intro l
  fin_cases l <;> first | rfl | exact he | skip
  change TicketLoop.cells h = data i h - (i+4)
  rw [TicketLoop.data,Nat.add_sub_cancel_left]

theorem begin_run (M : Mem) (h b i j k : ℕ) (z : Reg 76) (r : Reg 7)
    (hm : (begin M h b i).data.Bounded w) :
    Runs w quiet (outside (saved h b i) z r (home M i j k 0))
      (active (frame h b i j k) (begin M h b i).data.regs r M 91) 77 := by
  let a := frame h b i j k
  have jump : Next w quiet (outside (saved h b i) z r (home M i j k 0))
      (active a z r M 15) :=
    step_jump (t := 15) ((blocks false).1 0 _ rfl)
  have ass := setup_run (At.self (setup parserArgs)) a z (begin M h b i).data.regs M
    (parser_args M h b i j k) hm.1
  have lift := lift_run (left 90 r) (P := setup parserArgs) (b := 15) (Q := quiet)
    (exit := fun i => .halt (Fin.castAdd 7 i)) (blocks false).2.2.1 ass
  exact .head _ _ _ _ jump lift

def onExit (x : Outer h b) := if (parser x).val.isSome then 519 else 13

theorem prepare (tr : Prepared w i M N x) (j k : ℕ) (z : Reg 76) (r : Reg 7) :
    ∃ y t, t ≤ 77+ProfileCopy.cost x ∧
      Runs w quiet (outside (saved h b i) z r (home M i j k 0))
        (active (frame h b i j k) y r N (onExit x)) t ∧
      (∀ p, (parser x).val = some p → y 74 = data i h+(TicketSupply.supply p).val.length ∧
        y 13 = p.H ∧ y 27 = levels p.H ∧ y 25 = p.r) := by
  obtain ⟨s,t,go,mem,done,pc,le,live⟩ := tr.trace
  let a := frame h b i j k
  let emb := comp (right 76 a) (left 90 r)
  have start := begin_run M h b i j k z r tr.initial
  have run := lift_run emb (Q := quiet) (b := 91) (exit := leave) (blocks false).2.2.2.1 go
  have jump : Next w quiet (state emb 91 s) (active a s.data.regs r N (onExit x)) := by
    have si : quiet[91+s.pc]? = some (.jump (onExit x)) := by
      apply (blocks false).2.2.2.1
      rw [profile,List.getElem?_map,pc,Option.map_some,instr,onExit]
      split <;> rfl
    rw [← mem]
    exact step_jump (s := state emb 91 s) (t := onExit x) si
  refine ⟨s.data.regs,77+t+1,by omega,(start.trans run).trans (.single jump),?_⟩
  intro p hit
  rw [hit] at done pc
  have stop : ProfileCopy.program[s.pc]? = some (.halt 74) := pc
  rw [step_halt stop] at done
  exact ⟨Outcome.halt.inj done,live p hit⟩

theorem open_counter (M : Mem) (h b i j k n : ℕ) (z : Reg 76) (r : Reg 7)
    (he : z 74 = data i h+n)
    (hm : (Mixed.entry M (i+4) (data i h) n).data.Bounded w) :
    Runs w quiet (active (frame h b i j k) z r M 519)
      (inside (Fin.append (frame h b i j k) z) (Mixed.entry M (i+4) (data i h) n)) 7 :=
  setup_run (a := counterArgs) (Q := quiet) (b := 519) (blocks false).2.2.2.2.1
    _ r _ M (count_args M h b i j k n z he) hm.1

theorem close_counter {d e δ : ℕ} (a : Reg 90) (M : Mem) (x : ℕ) :
    Runs w quiet (inside a (Mixed.atPC 1 M d e δ d x))
      ⟨13,pair a (Mixed.regs M d e δ d x).regs M⟩ 2 := by
  let z := Mixed.atPC 12 M d e δ d x
  have go := inner_run a (s := Mixed.atPC 1 M d e δ d x) (z := z) rfl
    (w := w) (.single Mixed.finish.1) (.inl (by decide))
  exact go.trans (.single (step_jump (s := inside a z) (p := quiet) (t := 13)
    (atInner false 12 _ rfl)))

theorem return_outer (M : Mem) (h b i j k : ℕ) (z : Reg 76) (r : Reg 7) :
    Runs w quiet (active (frame h b i j k) z r M 13)
      (outside (saved h b i) z r (home M i (i+2+2) k 1)) 2 := by
  let f := full (saved h b i) z r
  let s := home M i j k 0
  let y := home M i (i+2+2) k 1
  have he : (Op.copy (B := .standard) 5 3).eval w s.data = some y.data := by
    rw [Op.eval_copy]
    congr 1
    refine Data.ext ?_ rfl
    funext u
    fin_cases u <;> rfl
  let x := active (frame h b i j k) z r M 13
  have next : Next w quiet x ⟨14,Relocate.data f y.data⟩ :=
    step_op (s := x) (o := .copy (headIdx 5) (headIdx 3)) ((blocks false).2.1 0 _ rfl)
      (Relocate.eval f he)
  exact .head _ _ _ _ next (.single
    (step_jump (s := ⟨14,Relocate.data f y.data⟩) (t := 1) ((blocks false).2.1 1 _ rfl)))

end DFVS.Flat.TicketCore
