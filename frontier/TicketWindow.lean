import TicketPatch

/-! # Holding a trial, the graph worker and current ticket in one memory -/
namespace DFVS.Flat.TicketPatch
open Cslib.WordRAM Link
open Slots (width)
open Induce (Mem)
open WorkMemory (pair)
open TicketLink (Worker)

def localWidth (q K : ℕ) := max (width q+2) (4*(K+1)+3)
def base (q K : ℕ) := 2^(localWidth q K+1)
def joint (q K : ℕ) (T B D : Mem) := pair (localWidth q K+1) (pair (width q) T B) D
def bits (q K t : ℕ) := max (localWidth q K+1) t + 1

theorem space (q K t : ℕ) : base q K+2^t ≤ 2^bits q K t :=
  (Nat.add_le_add (Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _))
    (Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _))).trans (high_room le_rfl)

theorem graph_word (q K : ℕ) (T B D : Mem) {i : ℕ} (h : Fits (width q) i) :
    joint q K T B D (2^width q+i) = B i :=
  (WorkMemory.low ((WorkMemory.fits h).mono (show width q+1 ≤ localWidth q K+1 by unfold localWidth; omega))).trans (WorkMemory.high _ _ _ _)

theorem digit_word (q K : ℕ) (T B D : Mem) (i : ℕ) :
    joint q K T B D (base q K+i) = D i := WorkMemory.high _ _ _ _

structure Window {V : Type} (q K h : ℕ) (T : Mem) (F : Reg)
    (a : Worker V) (s : State TicketCore.R) (y : Data R) : Prop where
  saved : ∀ r : Fin R, ∀ hr : r.val < 64, y.regs r = F ⟨r.val,hr⟩
  flag : y.regs 64 = LinkTrial.bit a.2
  pointer : y.regs 67 = base q K + TicketLoop.data 0 h
  regs : ∀ i, y.regs (layout.reg i) = s.data.regs i
  atBase : y.regs layout.base = base q K
  mem : y.mem = joint q K T a.1 s.data.mem
  clean : ∀ j : Fin R, 168 ≤ j.val → y.regs j = 0

variable {V : Type} {q K h t w n pc : ℕ} {T : Mem} {F : Reg} {a : Worker V}
  {s z : State TicketCore.R} {y u : Data R} {A : Segment R} {Q : Code}

theorem Window.view (win : Window q K h T F a s y) : View layout t (base q K) s.data y := by
  refine ⟨win.regs,win.atBase,?_⟩
  intro i _
  rw [win.mem,digit_word]

theorem outside (fr : Frame layout t (base q K) y u) (i : Fin R) (hi : i.val < 69) :
    u.regs i = y.regs i := by
  apply fr.regs
  · rintro rfl; contradiction
  · intro j e
    have he := congrArg Fin.val e
    change i.val = 69+j.val at he
    omega

theorem extra (fr : Frame layout t (base q K) y u) (i : Fin R) (hi : 168 ≤ i.val) :
    u.regs i = y.regs i := by
  apply fr.regs
  · rintro rfl; contradiction
  · intro j e
    have he := congrArg Fin.val e
    change i.val = 69+j.val at he
    have : j.val < 97 := j.isLt
    omega

theorem Window.transfer (win : Window q K h T F a s y) (hs : s.data.Bounded t)
    {P : Program .standard TicketCore.R} (go : Runs t P s z n)
    (v : View layout t (base q K) z.data u) (fr : Frame layout t (base q K) y u) :
    Window q K h T F a z u := by
  refine ⟨fun i hi => (outside fr i (by omega)).trans (win.saved i hi),
    (outside fr 64 (by decide)).trans win.flag,
    (outside fr 67 (by decide)).trans win.pointer,v.regs,v.base,?_,
    fun i hi => (extra fr i hi).trans (win.clean i hi)⟩
  have hh (i : ℕ) : u.mem (base q K+i) = z.data.mem i :=
    fr.full hs go (fun j => by rw [win.mem,digit_word]) v i
  funext i
  by_cases hi : i < base q K
  · rw [fr.mem i (.inl hi),win.mem]
    exact (WorkMemory.low hi).trans (WorkMemory.low hi).symm
  have he : i = base q K + (i-base q K) := (Nat.add_sub_cancel' (Nat.le_of_not_gt hi)).symm
  conv_lhs => rw [he]
  conv_rhs => rw [he]
  rw [hh,digit_word]

theorem Placed.pass (aLoc : Placed Q pc A) (room : base q K+2^t ≤ 2^w)
    (win : Window q K h T F a s y) (hs : s.data.Bounded t)
    (go : Runs t TicketMachine.quiet s z n) :
    ∃ u, Runs w Q ⟨loc pc s.pc,y⟩ ⟨loc pc z.pc,u⟩ (2*n) ∧ Window q K h T F a z u := by
  have tr := TicketPatch.pass go
  obtain ⟨u,steps,v,fr⟩ := aLoc.link.runs room fixed.2 hs win.view tr
  exact ⟨u,steps,win.transfer hs tr v fr⟩

theorem Placed.openPort (aLoc : Placed Q pc A) (room : base q K+2^t ≤ 2^w)
    (win : Window q K h T F a s y) (hs : s.data.Bounded t) (e : s.pc = TicketMachine.worker) :
    ∃ u, Runs w Q ⟨loc pc s.pc,y⟩ ⟨port pc,u⟩ 2 ∧ Window q K h T F a s u := by
  have get : patched[s.pc]? = some (.jump 555) := by rw [e,entry]
  have step : Next t patched s ⟨555,s.data⟩ := step_jump get
  obtain ⟨u,steps,v,fr⟩ := aLoc.link.next room fixed.2 hs win.view step
  exact ⟨u,steps,win.transfer (P := patched) hs (.refl _) v fr⟩

theorem Placed.resume (aLoc : Placed Q pc A) (win : Window q K h T F a s y)
    (e : s.pc = TicketMachine.worker) (go : Next t TicketMachine.program s z) (w : ℕ) :
    ∃ u, Runs w Q ⟨back pc A,y⟩ ⟨loc pc z.pc,u⟩ 2 ∧ Window q K h T F a z u := by
  obtain rfl := event e go
  let u := y.set (layout.reg 95) (s.data.regs 93)
  have step : Next w Q ⟨back pc A,y⟩ ⟨back pc A+1,u⟩ := by
    refine step_op (s := ⟨back pc A,y⟩) aLoc.move ?_
    rw [Op.eval_copy,win.regs]
  have fr : Frame layout t (base q K) y u := Frame.set ..
  have view := (win.view (t := t)).set 95 (s.data.regs 93)
  refine ⟨u,.head _ _ _ _ step (.single (step_jump (s := ⟨back pc A+1,u⟩) aLoc.jump)),
    fun i hi => (outside fr i (by omega)).trans (win.saved i hi),
    (outside fr 64 (by decide)).trans win.flag,(outside fr 67 (by decide)).trans win.pointer,
    view.regs,view.base,win.mem,fun i hi => (extra fr i hi).trans (win.clean i hi)⟩

theorem Placed.close (aLoc : Placed Q pc A) (win : Window q K h T F a s y)
    (stop : step t TicketMachine.program s = .halt 1) (w : ℕ) :
    ∃ u, Runs w Q ⟨loc pc s.pc,y⟩ ⟨pc+(body A).size,u⟩ 3 ∧
      u.mem = joint q K T a.1 s.data.mem ∧ u.regs 31 = LinkTrial.bit a.2 ∧
      ∀ r : Fin R, ∀ hr : r.val < 64, r ≠ 31 → u.regs r = F ⟨r.val,hr⟩ := by
  have go := aLoc.link.halt (win.view (t := t)) (halt stop) w
  let m := y.set layout.temp 1
  have fr : Frame layout t (base q K) y m := Frame.temp ..
  have last : Next w Q ⟨finish pc A,m⟩ ⟨pc+(body A).size,m.set 31 (m.regs 64)⟩ := by
    have he : pc+(body A).size = finish pc A+1 := by
      change pc+(1110+(2+(6+(A.size+3)))) = (pc+1110+2+6+A.size+2)+1
      omega
    rw [he]
    exact step_op (s := ⟨finish pc A,m⟩) aLoc.result (Op.eval_copy ..)
  refine ⟨_,.tail _ _ _ _ go last,win.mem,?_,?_⟩
  · rw [Data.set_regs,Function.update_self]
    exact (outside fr 64 (by decide)).trans win.flag
  intro i hi ne
  rw [Data.set_regs,Function.update_of_ne ne,outside fr i (by omega)]
  exact win.saved i hi

end DFVS.Flat.TicketPatch
