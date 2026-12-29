import LinkTables
import RootQuery

/-!
# Entering the first separator round and reaching the median input

The root, block and empty mask are the banks left by the split routine.
A branch on its status word dispatches a positive instance. At the end
of the linked search a zero in register 25 records failure. On success
the diagonal, wires, flow and both parent tables are already in place.
-/
namespace DFVS.Flat.LinkQuery
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (BankAt Words width GraphAt)
open Indexed (Mask zero one diff single)
open LinkBanks (Loc StateAt)
open Pivot (base)
open RootQuery (flow network)

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
  {key : V → ℕ} {B S : Mask V} {v : V} {q k j : ℕ} {x y z : Data 48}

def first := LinkBanks.masks.seq LinkTables.tables
def again := LinkBanks.install.seq LinkTables.tables

theorem first_good : first.Good := LinkBanks.good.seq LinkTables.good

theorem again_good : again.Good := LinkBanks.install_good.seq LinkTables.good

structure Reached (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (v : V) (S B : Mask V) : Prop where
  out : StateAt z d key q k j
  flag : z.regs 25 = (d.rootPair v B k).val.isSome.toNat
  keep : Slots.Keep y.mem z.mem (8*q) (base q)
  high : ∀ i, base q+180*q ≤ i → z.mem i = y.mem i
  block : BankAt z.mem key B (6*q)
  sep : BankAt z.mem key S (7*q)
  pivot : BankAt z.mem key (single v) (3*q)
  nodes : NetFlow.diag q key d z.mem
  wires : NetFlow.trip q key d (network d v B k) z.mem
  payload : ∀ a, (flow d v B k).val = some a →
    LinkBack.Reversed z d q ∧ NetFlow.Tables q z.mem key d a

theorem run (a : Segment 48) {t : ℕ} (r : a.RunsTo (width q) x y t)
    (cost : t ≤ 152*d.vs.length+138) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hk : k ≤ q)
    (h : LinkBanks.Masks x y d key q k j S B (single v)) :
    ∃ z u, (a.seq LinkTables.tables).RunsTo (width q) x z u ∧
      u ≤ 60*(d.rootPair v B k).time ∧ Reached x z d key q k j v S B := by
  obtain ⟨z,u,go,le,p⟩ := LinkTables.execute h.out hd hn hv hk h.w h.s h.t h.u h.i h.drop
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have low := Pivot.low hq
  refine ⟨z,_,r.seq go,?_,p.out,?_,?_,?_,?_,?_,?_,p.nodes,p.wires,p.payload⟩
  · have hi : u ≤ 60*(flow d v B k).time + 169 := le.trans (LinkTables.cost_le ..)
    rw [RootQuery.time_eq hd,RootQuery.amount]
    split <;> omega
  · rw [RootQuery.value hd,Option.isSome_map]
    exact p.flag
  · intro i l b
    exact (p.frame i (.inl b)).trans (h.high i l)
  · intro i b
    exact (p.frame i (.inr b)).trans (h.high i (by omega))
  · exact h.block.frame hn.lt (p.frame.keep (.inl (by omega)))
  · exact h.sep.frame hn.lt (p.frame.keep (.inl (by omega)))
  exact h.u.frame hn.lt (p.frame.keep (.inl (by omega)))

theorem retry (h : StateAt y d key q k j) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hk : k ≤ q)
    (a : BankAt y.mem key zero 0) (b : BankAt y.mem key B q)
    (s : BankAt y.mem key S (2*q)) (p : BankAt y.mem key (single v) (3*q)) :
    ∃ z t, again.RunsTo (width q) y z t ∧
      t ≤ 60*(d.rootPair v B k).time ∧ Reached y z d key q k j v S B := by
  obtain ⟨_,g,m⟩ := LinkBanks.prepare h hd hn hv a b s p
  exact run _ g (by omega) hd hn hv hk m

def gate : Segment 48 where
  size := 3
  code i := [.op (.const 0 1),.branch (.lt 0 14) (i+3),.halt 14]
  length _ := rfl

def beginRound := (gate.seq (Segment.assignments LinkBanks.args)).seq first

theorem good : beginRound.Good := by
  have h : gate.Good := by
    intro i
    simp [gate,Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,
      Instr.ReadsWidth,Op.ReadsWidth]
  exact (h.seq (Segment.assignments_good _)).seq first_good

theorem size : beginRound.size = 1241 := rfl

omit [Fintype V] [DecidableEq V] in
theorem pass {w : ℕ} (hw : Fits w 1) (yes : 1 < y.regs 14) :
    gate.RunsTo w y (y.set 0 1) 2 := by
  intro Q pc g
  have set : Next w Q ⟨pc,y⟩ ⟨pc+1,y.set 0 1⟩ :=
    step_op (s := ⟨pc,y⟩) g.cons.1 (Data.put_of_fits hw)
  refine .head _ _ _ _ set (.single ?_)
  unfold Next
  rw [step_branch g.cons.2.cons.1,if_pos (show (Cond.lt 0 14).Holds (y.set 0 1) from yes)]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem stop {w pc : ℕ} {Q : Program .standard 48} (hw : Fits w 1)
    (g : Link.At Q pc (beginRound.code pc)) (no : y.regs 14 ≤ 1) :
    Executes w Q ⟨pc,y⟩ (y.regs 14) 3 := by
  have a := (Segment.split (A := gate) (B := Segment.assignments LinkBanks.args)
    (Segment.split (A := gate.seq (Segment.assignments LinkBanks.args)) (B := first) g).1).1
  have set : Next w Q ⟨pc,y⟩ ⟨pc+1,y.set 0 1⟩ :=
    step_op (s := ⟨pc,y⟩) a.cons.1 (Data.put_of_fits hw)
  have branch : Next w Q ⟨pc+1,y.set 0 1⟩ ⟨pc+2,y.set 0 1⟩ := by
    unfold Next
    rw [step_branch a.cons.2.cons.1,if_neg (show ¬(Cond.lt 0 14).Holds (y.set 0 1)
      from Nat.not_lt.mpr no)]
  have halt : step w Q ⟨pc+2,y.set 0 1⟩ = .halt (y.regs 14) :=
    step_halt (s := ⟨pc+2,y.set 0 1⟩) a.cons.2.cons.2.single
  exact Executes.of_runs (show Runs _ _ _ _ 2 from .head _ _ _ _ set (.single branch))
    (.halt halt)

theorem execute (s : LinkSplit.Result x y d key q k)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (pos : 0 < k) (root : (d.pivot zero).val = some v) :
    ∃ z t, beginRound.RunsTo (width q) y z t ∧
      t ≤ 17+60*(d.rootPair v (diff one (single v)) k).time ∧
      Reached y z d key q k (k+1) v (single v) (diff one (single v)) := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have flag := s.flag
  rw [root,SplitStart.status,if_neg pos.ne'] at flag
  have enter := pass (y := y) (w := width q) ((Pivot.room hq).of_le (by omega)) (by omega)
  let m := y.set 0 1
  have params : LinkPivot.Params m d q k :=
    LinkSplit.params s.regs (fun i hi => Function.update_of_ne (by omega) _ _)
  obtain ⟨r,loc⟩ := LinkBanks.init params (show m.regs 14 = k+1 from flag) hq
  have a : StateAt (Arg.eval m LinkBanks.args) d key q k (k+1) := ⟨loc,s.words,s.graph⟩
  have p := s.ready
  rw [root,SplitStart.Ready,if_neg pos.ne'] at p
  obtain ⟨_,g,h⟩ := LinkBanks.execute a hd hn hv (S := single v)
    (B := diff one (single v)) p.a.read p.b.read p.s.read
  obtain ⟨z,t,go,le,out⟩ := run _ g le_rfl hd hn hv hk h
  exact ⟨z,_,(enter.seq r).seq go,Nat.add_le_add_left le 17,
    out.out,out.flag,out.keep,out.high,out.block,out.sep,out.pivot,out.nodes,out.wires,out.payload⟩

end DFVS.Flat.LinkQuery
