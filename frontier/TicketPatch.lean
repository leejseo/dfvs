import TicketStatic
import LinkService

/-! # The scheduler with a call to a graph worker -/
namespace DFVS.Flat.TicketPatch
open Cslib.WordRAM Link

abbrev R := 64 + 232
abbrev Cmd := Instr .standard R
abbrev Code := Program .standard R
abbrev Reg := Fin 64 → ℕ

def layout : Layout TicketCore.R R where
  reg i := ⟨69+i.val,by unfold R; unfold TicketCore.R at *; omega⟩
  base := 166
  temp := 167
  inj := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  base_ne := by intro i e; have := congrArg Fin.val e; change 166 = 69+i.val at this; unfold TicketCore.R at *; omega
  temp_ne := by intro i e; have := congrArg Fin.val e; change 167 = 69+i.val at this; unfold TicketCore.R at *; omega
  sep := by decide

def patched := TicketMachine.program.set TicketMachine.worker (.jump 555)

theorem length : patched.length = 555 := by
  rw [patched,List.length_set,TicketMachine.length]

theorem entry : patched[TicketMachine.worker]? = some (.jump 555) := by
  have h : TicketMachine.worker < TicketMachine.program.length := by
    rw [TicketMachine.length]; decide
  rw [patched,List.getElem?_set_self h]

theorem away {i : ℕ} (ne : i ≠ TicketMachine.worker) :
    patched[i]? = TicketMachine.program[i]? := by
  rw [patched,List.getElem?_set_ne ne.symm]

theorem fixed : Fixed patched := by
  have h : ∀ f ∈ patched, f = .jump 555 ∨ f ∈ TicketMachine.program := by
    intro f hf
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hf
    by_cases e : i = TicketMachine.worker
    · rw [e,entry,Option.some.injEq] at hi
      exact .inl hi.symm
    rw [away e] at hi
    exact .inr (List.mem_of_getElem? hi)
  constructor
  · intro f hf
    rcases h _ hf with rfl|a
    · trivial
    exact TicketMachine.fixed.2.1 _ a
  rintro ⟨f,hf,hw⟩
  rcases h _ hf with rfl|a
  · exact hw
  exact TicketMachine.fixed.2.2 ⟨_,a,hw⟩

theorem pass {w n : ℕ} {s t : State TicketCore.R}
    (go : Runs w TicketMachine.quiet s t n) : Runs w patched s t n := by
  induction go with
  | refl => exact .refl _
  | tail _ _ _ _ edge ih =>
    obtain ⟨ne,go⟩ := TicketMachine.closed edge
    exact .tail _ _ _ _ ih (by unfold Next step; rw [away ne]; exact go)

theorem reset : TicketMachine.program[TicketMachine.worker]? = some (.op (.copy 95 93)) := by
  have h : (TicketCore.code true)[TicketCore.worker]? = some (.op (.copy 95 93)) :=
    TicketCore.atInner true 0 _ rfl
  exact TicketMachine.place true TicketCore.worker _ (by rw [List.getElem?_map,h]; rfl)

theorem event {w : ℕ} {s t : State TicketCore.R} (pc : s.pc = TicketMachine.worker)
    (go : Next w TicketMachine.program s t) :
    t = ⟨TicketMachine.worker+1,s.data.set 95 (s.data.regs 93)⟩ := by
  have get : TicketMachine.program[s.pc]? = some (.op (.copy 95 93)) := pc.symm ▸ reset
  unfold Next at go
  rw [step_op get (Op.eval_copy _ _),Outcome.next.injEq,pc] at go
  exact go.symm

theorem halt {w : ℕ} {s : State TicketCore.R} (stop : step w TicketMachine.program s = .halt 1) :
    step w patched s = .halt 1 := by
  have ne : s.pc ≠ TicketMachine.worker := by
    intro h
    have get : TicketMachine.program[s.pc]? = some (.op (.copy 95 93)) := by rw [h,reset]
    rw [step_op get (Op.eval_copy _ _)] at stop
    contradiction
  unfold step
  rw [away ne]
  exact stop

def loads : List (Arg R) := [
  .const 65 2, .bin .add 65 166 65, .load 65 65,
  .const 66 3, .bin .add 66 166 66, .load 66 66]

def port (pc : ℕ) := loc pc 555
def site (pc : ℕ) := port pc + 2 + 6
def back (pc : ℕ) (A : Segment R) := site pc + A.size
def finish (pc : ℕ) (A : Segment R) := back pc A + 2

def code (A : Segment R) (pc : ℕ) : Code :=
  compile layout pc (finish pc A) patched ++
    ([.branch (.eq 64 35) (port pc+2),.jump (back pc A)] ++
    (Arg.code loads ++ (A.code (site pc) ++
    [.op (.copy (layout.reg 95) (layout.reg 93)),
     .jump (loc pc (TicketMachine.worker+1)),.op (.copy 31 64)])))

def body (A : Segment R) : Segment R where
  size := 1110+(2+(6+(A.size+3)))
  code := code A
  length pc := by
    unfold code
    rw [List.length_append,Link.length,length,List.length_append,List.length_append,
      List.length_append,Arg.length,A.length]
    rfl

theorem good {A : Segment R} (h : A.Good) : (body A).Good := by
  intro pc
  have link : Fixed (compile layout pc (finish pc A) patched) :=
    ⟨randFree _ _ _ fixed.1,noWidth _ _ _ fixed.2⟩
  have test : Fixed (r:=R) [.branch (.eq 64 35) (port pc+2),.jump (back pc A)] := by
    simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]
  have save : Fixed (r:=R) [.op (.copy (layout.reg 95) (layout.reg 93)),
     .jump (loc pc (TicketMachine.worker+1)),.op (.copy 31 64)] := by
    simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]
  exact link.append (test.append ((show Fixed (Arg.code loads) from Arg.fixed _).append
    ((h _).append save)))

structure Placed (Q : Code) (pc : ℕ) (A : Segment R) : Prop where
  link : Linked layout pc (finish pc A) patched Q
  test : Q[port pc]? = some (.branch (.eq 64 35) (port pc+2))
  skip : Q[port pc+1]? = some (.jump (back pc A))
  load : At Q (port pc+2) (Arg.code loads)
  worker : At Q (site pc) (A.code (site pc))
  move : Q[back pc A]? = some (.op (.copy (layout.reg 95) (layout.reg 93)))
  jump : Q[back pc A+1]? = some (.jump (loc pc (TicketMachine.worker+1)))
  result : Q[finish pc A]? = some (.op (.copy 31 64))

theorem placed {pc : ℕ} {Q : Code} {A : Segment R}
    (here : At Q pc ((body A).code pc)) : Placed Q pc A := by
  change At Q pc (_ ++ (_ ++ (_ ++ (_ ++ _)))) at here
  have h := here.right
  rw [Link.length,length] at h
  have h' := h.right
  have calls := h'.right
  rw [Arg.length] at calls
  have ret := calls.right
  rw [A.length] at ret
  exact ⟨here.left.linked,h.left.cons.1,h.left.cons.2.single,h'.left,calls.left,
    ret.cons.1,ret.cons.2.cons.1,ret.cons.2.cons.2.single⟩

end DFVS.Flat.TicketPatch
