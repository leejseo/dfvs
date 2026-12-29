import TicketWindow

/-! # Event arguments and the response bit -/
namespace DFVS.Flat.TicketPatch
open Cslib.WordRAM Link
open Slots (width)
open Induce (Mem)
open RamTicket (Outer parser)
open TicketLink (Worker)

def front (y : Data R) : Reg := fun i => y.regs (Fin.castAdd 232 i)

structure Header {V : Type} (q h b : ℕ) (H : Indexed.Data V) (F : Reg) : Prop where
  arcs : F 31 = H.es.length
  budget : F 32 = b
  count : F 33 = h
  address : F 34 = 2^width q
  zero : F 35 = 0
  cap : F 21 = q
  verts : F 22 = H.vs.length
  wordSize : F 25 = width q

variable {V : Type} {q K h b t w pc : ℕ} {T B C : Mem} {F : Reg} {a : Worker V}
  {s : State TicketCore.R} {y : Data R} {A : Segment R} {Q : Code}
  {x : Outer h b} {p : Profile h b} {u : p.Ticket} {H : Indexed.Data V}

theorem Window.front_eq (win : Window q K h T F a s y) : front y = F := by
  funext i
  exact win.saved _ i.isLt

theorem Window.loaded (win : Window q K h T F a s y) :
    Window q K h T F a s (Arg.eval y loads) := by
  have e (i : Fin R) (a : i.val ≠ 65) (b : i.val ≠ 66) :
      (Arg.eval y loads).regs i = y.regs i := by
    apply Arg.away
    simp [loads,Arg.dest]
    exact ⟨fun h => a (congrArg Fin.val h),fun h => b (congrArg Fin.val h)⟩
  refine ⟨fun i hi => (e _ (by omega) (by omega)).trans (win.saved i hi),
    (e 64 (by decide) (by decide)).trans win.flag,
    (e 67 (by decide) (by decide)).trans win.pointer,?_,
    (e layout.base (by decide) (by decide)).trans win.atBase,by rw [Arg.mem,win.mem],
    fun i hi => (e _ (by omega) (by omega)).trans (win.clean _ hi)⟩
  intro j
  apply Eq.trans _ (win.regs j)
  exact e _ (by change 69+j.val ≠ 65; omega) (by change 69+j.val ≠ 66; omega)

structure Loaded (w : ℕ) (y : Data R) (x : Outer h b) (p : Profile h b) (u : p.Ticket) : Prop where
  fields : y.regs 65 = x.1.val ∧ y.regs 66 = x.2.val
  accept : (parser x).val = some p
  row : Block.HoldsList (y.regs 67) ((TicketDigits.layout p).encode u) y.mem
  room : Fits w (y.regs 67 + ((TicketDigits.layout p).encode u).length)
  height : y.regs 96 = p.H
  levels_eq : y.regs 110 = levels p.H
  offset : y.regs 108 = p.r
  first : y.regs 80 = TicketLoop.top 0 h
  second : y.regs 81 = TicketLoop.top 0 h+h
  rows : ProfileParse.Rows y.mem (y.regs 166+y.regs 80) (y.regs 166+y.regs 81) p
  row_end : Fits w (y.regs 166+y.regs 81+(h+b)+1)

theorem Window.arguments (win : Window q K h T F a s y)
    (room : base q K+2^t ≤ 2^w) (hw : TicketLoop.width h b ≤ t)
    (held : TicketCore.Held 0 s.data.mem x) (hit : (parser x).val = some p)
    (row : Block.HoldsList (TicketLoop.data 0 h) ((TicketDigits.layout p).encode u) s.data.mem)
    (record : TicketCore.Record 0 s.data p) :
    Arg.Safe w y loads ∧ Loaded w (Arg.eval y loads) x p u := by
  have ha := (ParsedLoop.room h b).mono hw
  have h3 : Fits t 3 := ha.of_le (by
    unfold ParsedLoop.limit TicketLoop.top TicketLoop.data; omega)
  have h2 := h3.of_le (show 2 ≤ 3 by decide)
  have hbase : y.regs 166 = base q K := win.atBase
  have fits : Arg.Safe w y loads := by
    simp [Arg.Safe,loads,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,hbase]
    all_goals repeat' first | constructor | exact h2.mono (widen room) |
      exact h3.mono (widen room) | exact address room h2 | exact address room h3
  have v := win.loaded
  have w0 : (Arg.eval y loads).regs 166 = base q K := v.atBase
  have w1 : (Arg.eval y loads).regs 80 = TicketLoop.top 0 h := (v.regs 11).trans record.first
  have w2 : (Arg.eval y loads).regs 81 = TicketLoop.top 0 h+h := (v.regs 12).trans record.second
  refine ⟨fits,?_,hit,?_,?_,(v.regs 27).trans record.height,(v.regs 41).trans record.levels_eq,
    (v.regs 39).trans record.offset,w1,w2,?_,?_⟩
  · unfold TicketCore.Held at held
    rw [TicketDigits.outer_encode,Block.holdsList_cons_iff,Block.holdsList_cons_iff] at held
    simp [loads,Arg.eval,Arg.value,Arg.assign,Arg.dest,Function.update,hbase,win.mem,digit_word]
    exact ⟨held.1,held.2.1⟩
  · rw [win.loaded.pointer,Arg.mem,win.mem]
    intro i
    change joint q K T a.1 s.data.mem (base q K + TicketLoop.data 0 h + i.val) = _
    rw [Nat.add_assoc,digit_word]
    exact row i
  · rw [win.loaded.pointer,Nat.add_assoc,(TicketDigits.layout p).size]
    apply address room
    have hc : (TicketDigits.layout p).maxima.length ≤ TicketLoop.cells h := TicketDigits.cells_le p
    exact ha.of_le (by unfold ParsedLoop.limit TicketLoop.top; omega)
  · rw [w0,w1,w2,v.mem]
    constructor
    · intro i lo hi
      rw [Nat.add_assoc,digit_word,record.rows.width _ lo hi]
    intro i lo hi
    rw [Nat.add_assoc,digit_word,record.rows.size _ lo hi]
  · rw [w0,w2,Nat.add_assoc,Nat.add_assoc]
    unfold ParsedLoop.limit at ha
    apply address room
    exact ha.of_le (by omega)

def reply (q K : ℕ) (T C D : Mem) (a : Option (Indexed.Mask V)) (y : Data R) : Data R :=
  ⟨(y.set 64 (LinkTrial.bit a)).regs,joint q K T C D⟩

theorem Window.reply (win : Window q K h T F a s y) (B : Mem) (x : Option (Indexed.Mask V)) :
    Window q K h T F (B,x) s (TicketPatch.reply q K T B s.data.mem x y) := by
  refine ⟨?_,by simp [TicketPatch.reply],?_,?_,?_,rfl,?_⟩
  · intro i hi
    simp [TicketPatch.reply,show i ≠ 64 by intro e; subst i; contradiction,win.saved _ hi]
  · simp [TicketPatch.reply,win.pointer]
  · intro i
    have he : layout.reg i ≠ 64 := by
      intro e
      have := congrArg Fin.val e
      change 69+i.val = 64 at this
      omega
    simp only [TicketPatch.reply,Data.set_regs,Function.update_of_ne he,win.regs]
  · simp [TicketPatch.reply,show layout.base ≠ 64 by decide,win.atBase]
  · intro i hi
    simp [TicketPatch.reply,show i ≠ 64 by intro e; subst i; contradiction,win.clean _ hi]

theorem Placed.skipRun (atPC : Placed Q pc A) (head : Header q h b H F)
    {X : Indexed.Mask V} (win : Window q K h T F (B,some X) s y) (w : ℕ) :
    Runs w Q ⟨port pc,y⟩ ⟨back pc A,y⟩ 2 := by
  have nz : ¬ (Cond.eq 64 35).Holds y := by
    change y.regs 64 ≠ y.regs 35
    rw [win.flag,win.saved 35 (by decide)]
    exact head.zero.symm ▸ Nat.one_ne_zero
  have first : Next w Q ⟨port pc,y⟩ ⟨port pc+1,y⟩ := by
    unfold Next
    rw [step_branch atPC.test,if_neg nz]
  exact .head _ _ _ _ first (.single (step_jump atPC.skip))

theorem Placed.submit (atPC : Placed Q pc A) (head : Header q h b H F)
    (win : Window (V := V) q K h T F (B,none) s y) (hs : Arg.Safe w y loads) :
    Runs w Q ⟨port pc,y⟩ ⟨site pc,Arg.eval y loads⟩ 7 := by
  have hz : (Cond.eq 64 35).Holds y := by
    change y.regs 64 = y.regs 35
    exact win.flag.trans (head.zero.symm.trans (win.saved 35 (by decide)).symm)
  have first : Next w Q ⟨port pc,y⟩ ⟨port pc+2,y⟩ := by
    unfold Next
    rw [step_branch atPC.test,if_pos hz]
  exact .head _ _ _ _ first (Arg.run atPC.load hs)

end DFVS.Flat.TicketPatch
