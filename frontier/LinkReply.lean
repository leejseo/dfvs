import LinkZero

/-!
# Forwarding the pivot word through the split program

Register 9 is still the output of the internal-arc scan. The other
registers are reconstructed from the saved graph cursors and budget.
A return copy to register 8 preserves both outputs of the decoder.
The suffix starts with these very registers and no new assignments.
-/
namespace DFVS.Flat.LinkSplit
open Cslib.WordRAM
open Link (Arg Layout Segment)
open LinkPivot (Params)
open Induce (Mem Marks)
open Slots (width Words GraphAt)
open SplitStart (Bank reply ram status)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ}
  {q k w : ℕ} {y z : Data 48} {o : Option V}

def replyArgs : List (Arg 48) := [
  .const 0 0, .const 1 1, .const 2 2, .copy 3 23, .copy 4 23, .copy 5 20,
  .copy 6 19, .copy 7 18, .const 8 0, .const 10 0, .const 11 0,
  .const 12 0, .const 13 0]

def decode := Link.call layout replyArgs PivotReply.program 0 8

def finish := Link.call layout [] SplitStart.program 5 14

theorem decode_good : decode.Good := Link.call_good _ _ PivotReply.fixed.2 _ _

theorem finish_good : finish.Good := Link.call_good _ _ SplitStart.fixed.2 _ _

def suspended (y : Data 48) (d : Indexed.Data V) (q k : ℕ) : Bank :=
  let e := 8*q+2*d.vs.length
  ⟨y.mem,e,e,q,k,0,0,0,0,0⟩

structure Decoded (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ) (q k : ℕ)
    (o : Option V) : Prop where
  regs : Params z d q k
  mem : z.mem = y.mem
  bounded : (reply (suspended y d q k) key o).data.Bounded (width q)
  view : Link.View layout (width q) 0 (reply (suspended y d q k) key o).data z

private theorem preserve {u : Fin 48} {x : Data 13} {l : List (Arg 48)} {v : ℕ}
    (s : Params y d q k) (h : Link.Return layout l u w 0 y x v z)
    (hu : u.val < 18) (hl : ∀ a ∈ l, a.dest.val < 18) : Params z d q k := by
  apply params s
  intro i hi
  apply h.away i (by omega)
  · exact fun e => by have he := congrArg Fin.val e; simp only [layout,Layout.low] at he; omega
  · exact fun j e => by have he := congrArg Fin.val e; simp only [layout,Layout.low] at he; omega
  exact fun a h e => by have := hl a h; omega

set_option maxHeartbeats 500000 in
theorem decoded (s : Params y d q k) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hk : k ≤ q) (hm : Words (width q) y.mem)
    (input : y.regs 9 = PivotScan.encode key o) :
    ∃ z, decode.RunsTo (width q) y z (15+2*PivotReply.cost o) ∧ Decoded y z d key q k o := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := Pivot.room hq
  let a := suspended y d q k
  have ha : a.data.Bounded (width q) := by
    refine ⟨?_,hm⟩
    unfold Indexed.Data.vol at hv
    intro r
    fin_cases r <;> apply hi.of_le <;> simp [a,suspended,Bank.data] <;> omega
  have hf : Fits (width q) (PivotScan.encode key o) :=
    PivotReply.encode_fits o hn (hi.of_le (by omega))
  have ok : Arg.Safe (width q) y replyArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,replyArgs]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := PivotReply.entry a (PivotScan.encode key o)
  have hx : x.Bounded (width q) := PivotReply.entry_bounded ha hf
  have view : Link.View layout (width q) 0 x (Arg.eval y replyArgs) := by
    refine ⟨?_,rfl,fun i _ => by rw [Arg.mem,Nat.zero_add]; rfl⟩
    intro j
    fin_cases j <;> first | rfl | simp [x,PivotReply.entry,a,suspended,Bank.data,layout,
      Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,replyArgs,Function.update,s.volume,
      s.diag,s.arcpos,s.budget,input]
  have run := PivotReply.execute a key o hf
  have stop := PivotReply.finish (w := width q) a key o
  obtain ⟨z,go,post⟩ := Link.invoke (s := ⟨0,x⟩) (by simp : 0+2^width q ≤ 2^width q)
    PivotReply.fixed.2.2 ok hx view run stop 8
  rw [Link.ticks,show replyArgs.length = 13 from rfl,Nat.sub_add_cancel (by
    unfold PivotReply.cost; split <;> omega),show 13+2*PivotReply.cost o+2 =
    15+2*PivotReply.cost o by omega] at go
  refine ⟨z,go,preserve s post (by decide) (by simp [replyArgs,Arg.dest]),
    post.native (s := ⟨0,x⟩) rfl hx run,run.bounded hx,?_⟩
  obtain ⟨m,hv,_,_,rfl⟩ := post.data
  refine ⟨?_,?_,hv.mem⟩
  · intro j
    by_cases eq : layout.reg j = 8
    · have h : j = 8 := layout.inj (show layout.reg j = layout.reg 8 from eq)
      subst j
      rw [Data.set_regs,eq,Function.update_self]
      rfl
    rw [Data.set_regs,Function.update_of_ne eq,hv.regs]
  rw [Data.set_regs,Function.update_of_ne (by decide : layout.base ≠ 8)]
  exact hv.base

structure Finished [DecidableEq V] (y z : Data 48) (d : Indexed.Data V)
    (key : V → ℕ) (q k : ℕ) (o : Option V) : Prop where
  regs : Params z d q k
  flag : z.regs 14 = status k o
  ready : SplitStart.Ready z.mem q key d k o
  graph : GraphAt z.mem key d (8*q)
  words : Words (width q) z.mem
  frame : ∀ u, 3*q ≤ u → z.mem u = y.mem u

set_option maxHeartbeats 500000 in
theorem resume [DecidableEq V] (s : Decoded y z d key q k o)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (hg : GraphAt y.mem key d (8*q)) (hz : Marks y.mem key Indexed.zero 0 (8*q)) :
    ∃ u t, finish.RunsTo (width q) z u (2*(t+1)+2) ∧
      (5*d.vs.length+1)+t+1 = ram d.vs.length k o ∧ Finished y u d key q k o := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := Pivot.room hq
  obtain ⟨b,pc,t,go,stop,eq,ready,away⟩ := SplitStart.finish (w := width q) (k := k)
    (a := 0) (b := 0) hn.inj hn.lt hd rfl (hi.of_le (by unfold Indexed.Data.vol at hv; omega))
    (hi.of_le (by omega)) hg hz o
  let a := reply (suspended y d q k) key o
  have view : Link.View layout (width q) 0 a.data (Arg.eval z []) := s.view
  obtain ⟨u,run,post⟩ := Link.invoke (s := ⟨5,a.data⟩)
    (by simp : 0+2^width q ≤ 2^width q) SplitStart.fixed.2.2
    (args := []) trivial s.bounded view go stop 14
  have mem : u.mem = b.mem := post.native (s := ⟨5,a.data⟩) s.mem s.bounded go
  rw [Link.ticks,List.length_nil,Nat.zero_add] at run
  refine ⟨u,t,run,eq,preserve s.regs post (by decide) (by simp),post.reg,?_,?_,?_,?_⟩
  all_goals rw [mem]
  · exact ready
  · exact Block.HoldsList.frame hg (fun i h _ => away i (by omega))
  · exact (go.bounded s.bounded).2
  exact away

end DFVS.Flat.LinkSplit
