import LinkOut

/-!
# Reversing the wire records and linking the second search

Retain the forward flow array, use a new parent bank, exchange the
terminal names and set the augmentation budget to zero. The new wire
limit is the cursor returned by the reversal program.
-/
namespace DFVS.Flat.LinkBack
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width)
open LinkBanks (Loc)
open LinkForward (Positioned)
open LinkFlow (Regs Keeps)
open Pivot (base)
open NetBuild (wireBase)
open Induce (Mem)
open Cut.Net (Node Edge)

variable {V : Type} [Fintype V] {d : Indexed.Data V} {key : V → ℕ}
  {q k j : ℕ} {x y z : Data 48} {N : Mem}

def flipArgs : List (Arg 48) := [
  .const 0 0,.copy 1 35,.copy 2 37,.const 3 28,.bin .mul 3 3 27,.bin .add 3 34 3,
  .const 4 0,.const 5 0,.const 6 0,.const 7 0]

def changeArgs : List (Arg 48) := [
  .copy 37 24,.const 40 24,.bin .mul 40 40 27,.bin .add 40 34 40,
  .const 43 28,.bin .mul 43 43 27,.bin .add 43 34 43,.const 44 0,
  .copy 0 45,.copy 45 46,.copy 46 0]

def flip := Link.call (Layout.low (by decide : 7+2 ≤ 48)) flipArgs FlowReverse.program 0 24

def back := (flip.seq (Segment.assignments changeArgs)).seq LinkFlow.call

theorem good : back.Good := by
  have a : flip.Good := Link.call_good _ _ FlowReverse.fixed.2 _ _
  exact (a.seq (Segment.assignments_good _)).seq LinkFlow.good

theorem size : back.size = 356 := rfl

def Reversed (z : Data 48) (d : Indexed.Data V) (q : ℕ) :=
  Regs z d.nodes.val d.wires.val (2*q+2) (base q) (base q+28*q)
    (base q+16*q) (base q+24*q) (base q+40*q) 0 (2*q+1) (2*q)

theorem reverse {g : Flow.Network (Node V) (Edge d.rel)} (s : Loc y d q k j)
    (p : Positioned y d q k) (hq : 0 < q)
    (h : FlowReverse.Built (width q) (wireBase q) (base q+28*q)
      y.mem N (NetNodes.key q key) g d.wires.val) :
    ∃ z, flip.RunsTo (width q) y z (12+2*FlowReverse.cost d.wires.val) ∧
      z.mem = N ∧ Keeps y z ∧ z.regs 24 = base q+28*q+3*d.wires.val.length := by
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have ok : Arg.Safe (width q) y flipArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,flipArgs,Function.update,s.volume,s.base]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := FlowReverse.entry y.mem (wireBase q) (base q+28*q) d.wires.val
  unfold Positioned at p
  have reg (r : Fin 7) :
      (Arg.eval y flipArgs).regs ((Layout.low (by decide : 7+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,FlowReverse.entry,FlowReverse.Bank.data,Layout.low,
      Arg.eval,Arg.assign,Arg.value,Arg.dest,flipArgs,Function.update,s.volume,s.base,s.wire,p.last]
  obtain ⟨_,go,mem,halt⟩ := h.trace
  obtain ⟨z,run,val,hm,fr⟩ := Link.native (limit := 26) (by decide : 7+2 ≤ 48) (by decide)
    (by simp [flipArgs,Arg.dest]) FlowReverse.fixed.2.2 ok h.start reg rfl rfl go halt 24
  rw [Link.ticks,show flipArgs.length = 10 from rfl,show 10+2*(15*d.wires.val.length+1+1)+2 =
    12+2*FlowReverse.cost d.wires.val by unfold FlowReverse.cost; omega] at run
  exact ⟨z,run,hm.trans mem,fun i h => fr i h (by omega),val⟩

theorem setup (s : Loc y d q k j) (p : Positioned y d q k)
    (ptr : y.regs 24 = base q+28*q+3*d.wires.val.length) (hq : 0 < q) :
    (Segment.assignments changeArgs).RunsTo (width q) y (Arg.eval y changeArgs) 11 ∧
    Loc (Arg.eval y changeArgs) d q k j ∧ Reversed (Arg.eval y changeArgs) d q := by
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have ok : Arg.Safe (width q) y changeArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,changeArgs,Function.update,s.volume,s.base]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  unfold Positioned at p
  refine ⟨Segment.assign ok,⟨s.budget,s.volume,s.diag,s.size,s.endpos,s.arcpos,s.exponent,
    s.ctrl,s.base,s.wire,s.rounds⟩,⟨s.base,p.limit,ptr,p.count,p.flow,?_,p.head,p.bound,?_,
    rfl,p.sink,p.source⟩⟩
  all_goals simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,changeArgs,Function.update,s.volume,s.base]

def cost (d : Indexed.Data V) :=
  72+2*(FlowReverse.cost d.wires.val+FlowCall.cost d.nodes.val d.wires.val 0)

variable [DecidableEq V] {W S T U I D : Indexed.Mask V}

theorem simulate (s : Loc y d q k j) (p : Positioned y d q k) (hq : 0 < q)
    (f : Edge d.rel → ℕ)
    (h : NetFlow.Backward q y.mem N key d (d.net W S T U k I D) f) :
    ∃ z t, back.RunsTo (width q) y z t ∧ t ≤ cost d ∧
      z.mem = N ∧ Loc z d q k j ∧ Reversed z d q := by
  obtain ⟨A,_,_,r,_,b⟩ := h.calls
  obtain ⟨u,first,eq,fr,ptr⟩ := reverse s p hq r
  subst A
  have pu : Positioned u d q k := Regs.frame p fr
  obtain ⟨second,s1,p1⟩ := setup (LinkForward.same s fr) pu ptr hq
  obtain ⟨z,t,last,le,mem,g,_⟩ := LinkFlow.simulate (g := (d.net W S T U k I D).reverse)
    (key := NetNodes.key q key) p1 b
  refine ⟨z,_,(first.seq second).seq last,?_,mem,LinkForward.same s1 g,Regs.frame p1 g⟩
  unfold cost
  omega

structure Result (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (W S T U I D : Indexed.Mask V) (a : d.Tables) : Prop where
  out : LinkBanks.StateAt z d key q k j
  pos : Reversed z d q
  nodes : NetFlow.diag q key d z.mem
  wires : NetFlow.trip q key d (d.net W S T U k I D) z.mem
  frame : Slots.WritesIn y.mem z.mem (base q+24*q) (base q+180*q)
  data : NetFlow.Tables q z.mem key d a

open private NetFlow.preserve from NetFlow in
theorem execute (r : LinkForward.Result x y d key q k j W S T U I D)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) {a : d.Tables}
    (ok : (d.flowTables W S T U k I D).val = some a) :
    ∃ z t, back.RunsTo (width q) y z t ∧ t ≤ cost d ∧ Result y z d key q k j W S T U I D a := by
  let g := d.net W S T U k I D
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have small := hv
  unfold Indexed.Data.vol at small
  have nv : d.nodes.val.length ≤ 2*q := by rw [Indexed.Data.nodes_length]; omega
  have nw : d.wires.val.length ≤ 4*q := by rw [Indexed.Data.wires_length]; omega
  have edge : wireBase q+3*d.wires.val.length ≤ base q+16*q := by unfold wireBase; omega
  have fit : Fits (width q) (base q+40*q+(2*q+2)+12*d.wires.val.length+d.nodes.val.length) :=
    hi.of_le (by omega)
  obtain ⟨u,m,f,cap⟩ := r.calls
  have forward := f.result
  rw [ok] at forward
  obtain ⟨_,_,act⟩ := f.calls
  obtain ⟨Y,b⟩ := FlowReverse.execute r.out.words (g := g) (L := d.wires.val)
    (key := NetNodes.key q key) (c := wireBase q) (r := base q+28*q)
    r.wires (by omega) (hi.of_le (by omega))
  obtain ⟨_,_,nodes,_⟩ := NetFlow.preserve (N := Y) hv g r.out.graph r.nodes r.wires
    (fun i h => b.frame i (.inl (by omega)))
  have yf := act.flow.frame (mem' := Y) (fun i _ h => b.frame i
    (.inl (by rw [List.length_map] at h; omega)))
  obtain ⟨rows,parent,flag,rev,_⟩ := RamFlow.reach_run g.reverse hd.nodes_enum hd.wires_enum
    m.flow RamFlow.blank
  obtain ⟨N,c⟩ := FlowCall.execute (NetNodes.names hn) hd.nodes_enum hd.wires_enum b.words nodes
    b.records yf (par := base q+24*q) (b := base q+40*q)
    (by omega) (by omega) (by omega) (by omega) (by omega) fit
    (hi.of_le (by omega)) cap rev
  have backCall : NetFlow.Backward q y.mem N key d g m.flow := ⟨Y,_,flag,b,rev,c⟩
  obtain ⟨z,t,run,le,hz,sz,pz⟩ := simulate r.out.toLoc r.pos hq m.flow backCall
  subst N
  have ans : a = (m.flow,fun u => (m.parent u).isSome,fun v => (parent v).isSome) := by
    apply Option.some.inj
    rw [← ok,NetLayout.value,RamFlow.solveWith,forward]
    change some (m.flow,fun u => (m.parent u).isSome,fun v =>
        (RamFlow.reach g.reverse d.nodes.val d.wires.val m.flow v).isSome) = _
    rw [RamFlow.reach,rev]
  have low : ∀ i, i < base q+16*q → z.mem i = y.mem i := fun i h =>
    (c.frame i (.inl h)).trans (b.frame i (.inl (by omega)))
  obtain ⟨graph,_,nn,nw'⟩ := NetFlow.preserve hv g r.out.graph r.nodes r.wires low
  refine ⟨z,t,run,le,⟨sz,c.words,graph⟩,pz,nn,nw',?_,?_⟩
  · intro i hh
    rcases hh with l|h
    · by_cases h : i < base q+16*q ∨ base q+16*q+d.wires.val.length ≤ i
      · exact (c.frame i (by omega)).trans (b.frame i (.inl (by omega)))
      have hw : i-base q-16*q < d.wires.val.length := by omega
      let idx : Fin (d.wires.val.map m.flow).length := ⟨i-(base q+16*q),by rw [List.length_map]; omega⟩
      have dst := c.flow idx
      have src := act.flow idx
      change z.mem (base q+16*q+idx.val) = _ at dst
      change y.mem (base q+16*q+idx.val) = _ at src
      rw [show base q+16*q+idx.val = i by unfold idx; simp; omega] at dst src
      exact dst.trans src.symm
    exact (c.frame i (by omega)).trans (b.frame i (.inr (by omega)))
  rw [ans]
  refine ⟨c.flow,?_,c.marks⟩
  intro u
  have := (NetNodes.names hn).lt u
  rw [c.frame _ (by omega),b.frame _ (.inl (by omega))]
  exact act.marks u

end DFVS.Flat.LinkBack
