import TicketAccess

/-! # Compiled ticket steps, with one explicit segment per attempted proposal -/
namespace DFVS.Flat.TicketPatch
open Cslib.WordRAM Link
open Induce (Mem)
open TicketLink (Worker Step)
open Indexed (Mask)
open RamTicket (Outer)

variable {V : Type} [Fintype V] [DecidableEq V] {q K h b t w pc n : ℕ} {T B C : Mem}
    {F : Reg} {a c : Worker V} {s z : State TicketCore.R} {y : Data R}
    {A : Segment R} {Q : Code} {H : Indexed.Data V} {W : Mask V} {key : V → ℕ}

abbrev Witness (h b : ℕ) := Branch h b → Mem → Mem → Prop

def Unrestricted : Witness h b := fun _ _ _ => True

def Strong (key : V → ℕ) (q : ℕ) (H : Indexed.Data V) (W : Mask V) (P : Witness h b)
    (a : Worker V) (r : Branch h b) (c : Worker V) :=
  Step q key H W a r c ∧ (a.2 = none → P r a.1 c.1)

variable {P : Witness h b}

/-- A call takes place at a real segment in the caller. Registers 0 through 63
are the caller's, 64 is the sticky flag and 65--67 are arguments. -/
inductive Trip (w q K h b : ℕ) (key : V → ℕ) (H : Indexed.Data V) (W : Mask V) (T : Mem)
    (F : Reg) (Q : Code) (A : Segment R) (P : Witness h b) : State R → State R → ℕ → Prop where
  | run {s z : State R} {n : ℕ} (go : Runs w Q s z n) : Trip w q K h b key H W T F Q A P s z n
  | test {pc : ℕ} {B C : Mem} {s : State TicketCore.R} {y : Data R}
      {x : Outer h b} {p : Profile h b} {u : p.Ticket}
      (atCode : At Q pc (A.code pc))
      (args : Header q h b H F)
      (win : Window (V := V) q K h T F (B,none) s y)
      (loaded : Loaded w y x p u)
      (actual : TicketSearch.Attempt q key H W ⟨p,u⟩ B C) (aux : P ⟨p,u⟩ B C) :
      Trip w q K h b key H W T F Q A P ⟨pc,y⟩
        ⟨pc+A.size,reply q K T C s.data.mem (H.visit W none (⟨p,u⟩ : Branch h b)).val y⟩
        (TicketSearch.fee H W none (⟨p,u⟩ : Branch h b))
  | seq {s u z : State R} {m n : ℕ}
      (l : Trip w q K h b key H W T F Q A P s u n)
      (r : Trip w q K h b key H W T F Q A P u z m) :
      Trip w q K h b key H W T F Q A P s z (n+m)

/-- A sufficient implementation specification for the remaining proposal segment. -/
def Contract (A : Segment R) (w q K h b : ℕ) (key : V → ℕ) (H : Indexed.Data V) (W : Mask V)
    (T : Mem) (F : Reg) (k : ℕ) (P : Witness h b) : Prop :=
  ∀ {B C : Mem} {s : State TicketCore.R} {y : Data R} {x : Outer h b}
    {p : Profile h b} {u : p.Ticket},
      Header q h b H F → Window (V := V) q K h T F (B,none) s y → Loaded w y x p u →
      TicketSearch.Attempt q key H W ⟨p,u⟩ B C → P ⟨p,u⟩ B C →
      ∃ m, m ≤ k*TicketSearch.fee H W none (⟨p,u⟩ : Branch h b) ∧
        A.RunsTo w y (reply q K T C s.data.mem (H.visit W none (⟨p,u⟩ : Branch h b)).val y) m

abbrev Trace (w q K h b : ℕ) (key : V → ℕ) (H : Indexed.Data V) (W : Mask V)
    (T : Mem) (F : Reg) (Q : Code) (A : Segment R) :=
  Trip w q K h b key H W T F Q A Unrestricted

abbrev Serves (A : Segment R) (w q K h b : ℕ) (key : V → ℕ) (H : Indexed.Data V)
    (W : Mask V) (T : Mem) (F : Reg) (k : ℕ) :=
  Contract A w q K h b key H W T F k Unrestricted

theorem Trip.runs {s z : State R} {k : ℕ}
    (tr : Trip w q K h b key H W T F Q A P s z n) (hk : 1 ≤ k)
    (graph : Contract A w q K h b key H W T F k P) :
    ∃ m ≤ k*n, Runs w Q s z m := by
  induction tr with
  | run go => exact ⟨_,Nat.le_mul_of_pos_left _ hk,go⟩
  | test loc args win loaded act aux =>
    obtain ⟨m,le,go⟩ := graph args win loaded act aux
    exact ⟨m,le,go loc⟩
  | seq _ _ a b =>
    obtain ⟨m,le,go⟩ := a
    obtain ⟨v,lt,next⟩ := b
    rw [Nat.mul_add]
    exact ⟨m+v,Nat.add_le_add le lt,go.trans next⟩

theorem Step.result {r : Branch h b} (ev : TicketLink.Step q key H W a r c) :
    (H.visit W a.2 r).val = c.2 := by
  cases ev <;> rfl

theorem split {L : List (Branch h b)}
    (tr : TicketMachine.Walk t (Strong key q H W P) s z a L c n)
    (U : List (Branch h b)) :
    TicketSearch.bill H W a.2 (L++U) =
      TicketSearch.bill H W a.2 L + TicketSearch.bill H W c.2 U := by
  induction tr generalizing U with
  | pass _ => simp [TicketSearch.bill]
  | call _ _ _ _ _ step _ =>
    simp only [List.cons_append,List.nil_append,TicketSearch.bill,Step.result step.1,Nat.add_zero]
  | seq _ _ l r => rw [List.append_assoc,l,r,l,Nat.add_assoc]

theorem walk {L : List (Branch h b)}
    (tr : TicketMachine.Walk t (Strong key q H W P) s z a L c n)
    (atPC : Placed Q pc A) (room : base q K+2^t ≤ 2^w) (hw : TicketLoop.width h b ≤ t)
    (head : Header q h b H F) (win : Window q K h T F a s y) (hs : s.data.Bounded t) :
    ∃ u m, Trip w q K h b key H W T F Q A P ⟨loc pc s.pc,y⟩ ⟨loc pc z.pc,u⟩ m ∧
      Window q K h T F c z u ∧ m ≤ 11*n + TicketSearch.bill H W a.2 L := by
  induction tr generalizing y with
  | pass go =>
    obtain ⟨u,steps,last⟩ := atPC.pass room win hs go
    exact ⟨u,_,.run steps,last,by omega⟩
  | call e held hit row profile work go =>
    obtain ⟨u,enter,live⟩ := atPC.openPort room win hs e
    obtain ⟨event,aux⟩ := work
    cases event with
    | skip =>
      have skip := atPC.skipRun head live w
      obtain ⟨v,last,done⟩ := atPC.resume live e go w
      exact ⟨v,_,.run ((enter.trans skip).trans last),done,by omega⟩
    | @test B C _ test =>
      obtain ⟨safe,args⟩ := live.arguments room hw held hit row profile
      have load := atPC.submit head live safe
      have act := Trip.test atPC.worker head live.loaded args test (aux rfl)
      obtain ⟨v,last,done⟩ := atPC.resume (live.loaded.reply C _) e go w
      refine ⟨v,_,.seq (.seq (.run (enter.trans load)) act) (.run last),done,?_⟩
      simp only [TicketSearch.bill]
      omega
  | seq left right l r =>
    obtain ⟨u,m,go,du,le⟩ := l win hs
    obtain ⟨v,j,last,dv,lt⟩ := r du (left.runs.bounded hs)
    refine ⟨v,m+j,go.seq last,dv,?_⟩
    rw [split left]
    omega

theorem run {L : List (Branch h b)}
    (tr : TicketMachine.Walk t (Strong key q H W P) s z a L c n)
    (atPC : Placed Q pc A) (room : base q K+2^t ≤ 2^w) (hw : TicketLoop.width h b ≤ t)
    (head : Header q h b H F) (win : Window q K h T F a s y) (hs : s.data.Bounded t)
    (stop : step t TicketMachine.program z = .halt 1) :
    ∃ u m, Trip w q K h b key H W T F Q A P ⟨loc pc s.pc,y⟩ ⟨pc+(body A).size,u⟩ m ∧
      u.mem = joint q K T c.1 z.data.mem ∧ u.regs 31 = LinkTrial.bit c.2 ∧
      (∀ r : Fin R, ∀ hr : r.val < 64, r ≠ 31 → u.regs r = F ⟨r.val,hr⟩) ∧
      m ≤ 11*n + TicketSearch.bill H W a.2 L + 3 := by
  obtain ⟨v,j,go,done,le⟩ := walk tr atPC room hw head win hs
  obtain ⟨u,last,mem,flag,preserve⟩ := atPC.close done stop w
  exact ⟨u,_,go.seq (.run last),mem,flag,preserve,by omega⟩

end DFVS.Flat.TicketPatch
