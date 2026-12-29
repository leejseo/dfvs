import LinkCall
import FlowCall

/-!
# Linked flow from resident node, wire and flow arrays

The head clearing scan, dart constructor and augmenting search use
one register file. The stack base is the exact end pointer returned
by the dart constructor. Register 25 receives the search result bit.
-/
namespace DFVS.Flat.LinkFlow
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Induce (Mem)

variable {V E : Type} {key : V → ℕ} {g : Flow.Network V E} {vs : List V} {L : List E}
  {q i c fb par b p k w src dst : ℕ} {y z t : Data 48} {P N : Mem}
  {ok : Bool} {start : E → ℕ} {a : RamFlow.Banks V E}

def Keeps (y z : Data 48) := ∀ r : Fin 48, 26 ≤ r.val → z.regs r = y.regs r

theorem Keeps.trans (h : Keeps y z) (l : Keeps z t) : Keeps y t :=
  fun r hr => (l r hr).trans (h r hr)

structure Regs (y : Data 48) (vs : List V) (L : List E) (q i c fb par b p src dst : ℕ) : Prop where
  nodes : y.regs 34 = i
  limit : y.regs 36 = i+2*vs.length
  last : y.regs 37 = c+3*L.length
  count : y.regs 38 = L.length
  flow : y.regs 39 = fb
  parent : y.regs 40 = par
  head : y.regs 41 = b
  bound : y.regs 42 = q
  wires : y.regs 43 = c
  budget : y.regs 44 = p
  source : y.regs 45 = src
  sink : y.regs 46 = dst

theorem Regs.frame (s : Regs y vs L q i c fb par b p src dst) (h : Keeps y z) :
    Regs z vs L q i c fb par b p src dst :=
  ⟨(h 34 (by decide)).trans s.nodes,(h 36 (by decide)).trans s.limit,
    (h 37 (by decide)).trans s.last,(h 38 (by decide)).trans s.count,
    (h 39 (by decide)).trans s.flow,(h 40 (by decide)).trans s.parent,
    (h 41 (by decide)).trans s.head,(h 42 (by decide)).trans s.bound,
    (h 43 (by decide)).trans s.wires,(h 44 (by decide)).trans s.budget,
    (h 45 (by decide)).trans s.source,(h 46 (by decide)).trans s.sink⟩

def headArgs : List (Arg 48) := [
  .const 0 0, .const 1 2, .copy 2 34, .copy 3 36, .copy 4 41, .const 5 0, .const 6 0]

def dartArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 43,.copy 3 37,.copy 4 41,.bin .add 5 4 42,
  .copy 6 39,.const 7 0,.const 8 0,.const 9 0,.const 10 0,.const 11 0,.const 12 0]

def liveArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.const 2 2,.const 3 3,.const 4 4,.const 5 5,
  .copy 6 45,.copy 7 46,.copy 8 41,.copy 9 40,.copy 10 24,.copy 11 34,.copy 12 36,
  .copy 13 34,.copy 14 24,.copy 15 44,.const 16 0,.const 17 0,.const 18 0,
  .const 19 0,.const 20 0,.const 21 0,.const 22 0]

def heads := Link.call (Layout.low (by decide : 6+2 ≤ 48)) headArgs SccReset.program 0 0
def darts := Link.call (Layout.low (by decide : 12+2 ≤ 48)) dartArgs FlowLink.program 0 24
def live := Link.call (Layout.low (by decide : 22+2 ≤ 48)) liveArgs FlowStep.program 0 25
def call := (heads.seq darts).seq live

theorem good : call.Good := by
  have h : heads.Good := Link.call_good _ _ SccReset.fixed.2 _ _
  have d : darts.Good := Link.call_good _ _ FlowLink.fixed.2 _ _
  have l : live.Good := Link.call_good _ _ FlowStep.fixed.2 _ _
  exact (h.seq d).seq l

theorem size : call.size = 301 := rfl

theorem head_run (s : Regs y vs L q i c fb par b p src dst)
    (hx : (FlowRows.clearEntry y.mem i b vs).data.Bounded w)
    (run : Runs w SccReset.program (FlowRows.clearEntry y.mem i b vs)
      ⟨6,SccReset.regs P (i+2*vs.length) (i+2*vs.length) b k⟩ (6*vs.length+1)) :
    ∃ z, heads.RunsTo w y z (9+2*FlowRows.clearCost vs) ∧ z.mem = P ∧ Keeps y z := by
  have hi : Fits w 2 := hx.1 1
  have ho : Arg.Safe w y headArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,headArgs,hi,fits_zero]
  let x := FlowRows.clearEntry y.mem i b vs
  have reg (r : Fin 6) :
      (Arg.eval y headArgs).regs ((Layout.low (by decide : 6+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,FlowRows.clearEntry,SccReset.regs,Layout.low,
      Arg.eval,Arg.assign,Arg.value,Arg.dest,headArgs,Function.update,s.nodes,s.limit,s.head]
  let u := SccReset.regs P (i+2*vs.length) (i+2*vs.length) b k
  have stop : step w SccReset.program ⟨6,u⟩ = .halt 0 :=
    step_halt (s := ⟨6,u⟩) (i := 0) rfl
  obtain ⟨z,r,_,mem,fr⟩ := Link.native (limit := 26) (by decide : 6+2 ≤ 48) (by decide)
    (by simp [headArgs,Arg.dest]) SccReset.fixed.2.2 ho hx reg rfl rfl run stop 0
  rw [Link.ticks,show headArgs.length = 7 from rfl,show 7+2*(6*vs.length+1+1)+2 =
    9+2*FlowRows.clearCost vs by unfold FlowRows.clearCost; omega] at r
  exact ⟨z,r,mem,fun u h => fr u h (by omega)⟩

theorem dart_run {m : FlowLink.Bank} (s : Regs y vs L q i c fb par b p src dst)
    (hx : (FlowRows.entry y.mem c fb b q L).data.Bounded w)
    (run : FlowLink.Run w 0 (FlowRows.entry y.mem c fb b q L) 39 m (39*L.length+1))
    (eq : m.p = b+q+12*L.length) :
    ∃ z, darts.RunsTo w y z (15+2*FlowRows.linkCost L) ∧ z.mem = m.mem ∧
      Keeps y z ∧ z.regs 24 = b+q+12*L.length := by
  have hi : Fits w (b+q) := hx.1 5
  have h1 : Fits w 1 := hx.1 1
  have ho : Arg.Safe w y dartArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,dartArgs,Function.update,s.head,s.bound,
      hi,h1,fits_zero]
  let x := FlowRows.entry y.mem c fb b q L
  have reg (r : Fin 12) :
      (Arg.eval y dartArgs).regs ((Layout.low (by decide : 12+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,FlowRows.entry,FlowLink.Bank.data,Layout.low,
      Arg.eval,Arg.assign,Arg.value,Arg.dest,dartArgs,Function.update,s.wires,s.last,s.head,
      s.bound,s.flow]
  have stop : step w FlowLink.program ⟨39,m.data⟩ = .halt m.p :=
    step_halt (s := ⟨39,m.data⟩) (i := 5) rfl
  obtain ⟨z,r,val,mem,fr⟩ := Link.native (limit := 26) (by decide : 12+2 ≤ 48) (by decide)
    (by simp [dartArgs,Arg.dest]) FlowLink.fixed.2.2 ho hx reg rfl rfl run stop 24
  rw [Link.ticks,show dartArgs.length = 13 from rfl,show 13+2*(39*L.length+1+1)+2 =
    15+2*FlowRows.linkCost L by unfold FlowRows.linkCost; omega] at r
  exact ⟨z,r,mem,fun u h => fr u h (by omega),val.trans eq⟩

set_option maxHeartbeats 700000 in
theorem live_run [DecidableEq V] [DecidableEq E]
    (s : Regs y vs L q i c fb par b p (key g.src) (key g.dst))
    (ptr : y.regs 24 = b+q+12*L.length)
    (h : FlowLive.Done (FlowCall.layout w q i fb par b y.mem key g vs L) start p N k ok a) :
    ∃ z t, live.RunsTo w y z t ∧ t ≤ 25+2*FlowLive.cost vs L p ∧ z.mem = N ∧
      Keeps y z ∧ z.regs 25 = ok.toNat := by
  have hi : Fits w 5 := h.initial.1 5
  have ho : Arg.Safe w y liveArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,liveArgs]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := FlowLive.entry (FlowCall.layout w q i fb par b y.mem key g vs L) start p
  have reg (r : Fin 22) :
      (Arg.eval y liveArgs).regs ((Layout.low (by decide : 22+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,FlowLive.entry,FlowLive.config,FlowCall.layout,
      FlowLive.bank,FlowLive.cursor,FlowLive.vertex,FlowLive.depth,FlowLive.Layout.stop,
      FlowSetup.ready,FlowStep.atPC,FlowStep.Bank.data,Layout.low,Arg.eval,Arg.assign,
      Arg.value,Arg.dest,liveArgs,Function.update,s.source,s.sink,s.head,s.parent,
      s.nodes,s.limit,s.budget,ptr]
  obtain ⟨u,t,le,run,eq,stop⟩ := h.trace
  obtain ⟨z,r,val,mem,fr⟩ := Link.native (limit := 26) (by decide : 22+2 ≤ 48) (by decide)
    (by simp [liveArgs,Arg.dest]) FlowStep.fixed.2.2 ho h.initial reg rfl rfl run stop 25
  refine ⟨z,_,r,?_,mem.trans eq,fun u h => fr u h (by omega),val⟩
  rw [Link.ticks,show liveArgs.length = 23 from rfl]
  change t+1 ≤ FlowLive.cost vs L p at le
  omega

theorem simulate [DecidableEq V] [DecidableEq E]
    (s : Regs y vs L q i c fb par b p (key g.src) (key g.dst))
    (h : FlowCall.Computed w q i c fb par b y.mem N key g start vs L p k ok a) :
    ∃ z t, call.RunsTo w y z t ∧ t ≤ 49+2*FlowCall.cost vs L p ∧ z.mem = N ∧
      Keeps y z ∧ z.regs 25 = ok.toNat := by
  obtain ⟨P,rows,done⟩ := h.trace
  obtain ⟨B,u,m,init,wipe,_,_,hx,go,eq,ptr⟩ := rows.trace
  obtain ⟨d,r1,h1,f1⟩ := head_run s init wipe
  subst B
  obtain ⟨e,r2,h2,f2,v⟩ := dart_run (s.frame f1) hx go ptr
  have ep := h2.trans eq
  rw [← ep] at done
  obtain ⟨z,t,r3,le,hz,f3,val⟩ := live_run (s.frame (f1.trans f2)) v done
  refine ⟨z,_,(r1.seq r2).seq r3,?_,hz,(f1.trans f2).trans f3,val⟩
  unfold FlowCall.cost FlowRows.cost
  omega

end DFVS.Flat.LinkFlow
