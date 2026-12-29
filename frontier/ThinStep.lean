import MaskLoad
import ThinCounter
import GateSelect
import WalkState

/-! # Reducing the current subset to a prescribed cardinality -/
namespace DFVS.Flat.ThinCounter
open Cslib.WordRAM
open Induce (Mem)
open Indexed (Code Mask zero)
open Slots (Words GraphAt BankAt width)
open GateMachine (config bits entry atPC Preserved)
open Pivot (base)
open Slots (Keep stride)
open private extend from GateMachine

variable {V : Type} [DecidableEq V] [Fintype V] {M N : Mem} {d : Indexed.Data V}
  {key : V → ℕ} {q b s j h : ℕ} {T : Mask V}

def task (d : Indexed.Data V) (T : Mask V) (s j : ℕ) :=
  d.enumSub (choose d s) (d.vs.filter T) zero (j+1,zero)

def cost (d : Indexed.Data V) (T : Mask V) (s j : ℕ) :=
  GateMachine.startCost d T + 3*d.vs.length + 30*(task d T s j).time

omit [Fintype V] in
theorem select_val (d : Indexed.Data V) (T : Mask V) (s j : ℕ) :
    (d.select T (d.hasSize s) j).val = (task d T s j).val.2 := by
  change ((do
    let r ← d.subsets T (choose d s) (j+1,zero)
    pure r.2 : Code (Mask V))).val = _
  rw [Code.val_bind,Indexed.Data.subsets,Code.val_bind,Indexed.Data.val_list]
  rfl

omit [Fintype V] in
theorem select_time (d : Indexed.Data V) (T : Mask V) (s j : ℕ) :
    (d.select T (d.hasSize s) j).time = (task d T s j).time + 2*d.vs.length+4 := by
  change ((do
    let r ← d.subsets T (choose d s) (j+1,zero)
    pure r.2 : Code (Mask V))).time = _
  simp only [Code.time_bind,Code.time_pure,Indexed.Data.subsets,Code.val_bind,Indexed.Data.val_list,
    Indexed.Data.time_list,task]
  omega

omit [Fintype V] in
theorem cost_le (d : Indexed.Data V) (T : Mask V) (s j : ℕ) :
    cost d T s j ≤ 30*(d.select T (d.hasSize s) j).time := by
  have := GateMachine.start_le d T
  rw [cost,select_time]
  omega

structure Counted (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (T : Mask V)
    (s j : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  frame : Preserved q M N
  result : BankAt N key (d.select T (d.hasSize s) j).val (7*q)
  initial : ((entry M j).data (config q d T s s)).Bounded (bits q s j)
  trace : let a := config q d T s s
    let w := bits q s j
    ∃ z t, Runs w program (atPC a 0 (entry M j)) (atPC a 40 z) t ∧ z.mem = N ∧
      step w program (atPC a 40 z) = .halt 1 ∧ t+1 ≤ 30*(task d T s j).time

structure Loaded (q src : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (T : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  frame : Preserved q M N
  keys : Block.HoldsList (12*q) ((d.vs.filter T).map key) N
  candidate : BankAt N key zero (6*q)
  answer : BankAt N key zero (7*q)
  trace : ∃ A B H L, Scatter.Copied (width q) M A key d T q (8*q) src 0 ∧
    Reinsert.Extracted (width q) A B key d T (8*q) 0 (12*q) ∧
    SccReset.Cleared (width q) q (base q) B H key d ∧
    Scatter.Copied (width q) H L key d zero q (8*q) (base q+6*q) (6*q) ∧
    Scatter.Copied (width q) L N key d zero q (8*q) (base q+6*q) (7*q)

omit [Fintype V] [DecidableEq V] in
theorem load {src : ℕ} (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (ht : BankAt M key T src)
    (lo : q ≤ src) (hi : src+q ≤ 20*q) :
    ∃ N, Loaded q src M N key d T := by
  have a : MaskLoad.Setup q M key d := ⟨hd,hn,hv,hm,hg⟩
  have bound := Pivot.low a.hq
  obtain ⟨N,c⟩ := GateMachine.prepare hd hn hv hm hg T
  obtain ⟨A,B,H,L,x,t⟩ := c.trace
  exact ⟨N,c.words,c.graph,c.frame,c.keys,c.candidate,c.answer,A,B,H,L,
    MaskLoad.move a x (by omega) ht (.inr (by omega)) (by
      have := WalkState.big a.hq; unfold RegionStage.base at this; omega),t⟩

theorem counted (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hs : s ≤ 2*q) (j : ℕ) {P : Mem} {src : ℕ} (h : Loaded q src P M key d T) :
    ∃ N, Counted q M N key d T s j := by
  let a := config q d T s s
  let w := bits q s j
  have g := GateMachine.ready hd hn hv hs le_rfl T j
  have z0 : (d.card zero).val = 0 := by rw [hd.card,Indexed.read_zero]; rfl
  have start : GateMachine.Holds a w key d zero (j+1,zero) (entry M j) :=
    ⟨h.words,h.graph,h.candidate,z0.symm,rfl,h.answer,GateMachine.rank_fit _ _ _⟩
  obtain ⟨z,t,go,out,stable,done,le⟩ := loop g start (L := d.vs.filter T)
    le_rfl rfl h.keys (hd.verts.nodup.filter _) (fun _ _ => rfl) rfl
  have last : GateMachine.Run w a 28 z 40 z 1 := (GateMachine.finish done).1
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  refine ⟨z.mem,out.words,out.graph,.high hq stable,?_,GateMachine.initial g h.words,
    z,_,go.trans (extend last),rfl,step_halt (i := 1) rfl,?_⟩
  · rw [select_val]; exact out.answer
  · simp only [config] at le; unfold task; omega

omit [Fintype V] in
theorem Counted.halt (r : Counted q M N key d T s j) :
    ∃ t ≤ 30*(task d T s j).time,
      run (bits q s j) program t (atPC (config q d T s s) 0 (entry M j)) = some (1,t) := by
  obtain ⟨z,t,go,_,stop,le⟩ := r.trace
  exact ⟨_,le,(Executes.of_runs go (.halt stop)).run_eq⟩

end DFVS.Flat.ThinCounter
