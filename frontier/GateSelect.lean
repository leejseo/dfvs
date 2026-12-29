import GateStart

/-!
# The completed terminal selector

The selector counts through all subsets in the indexed order. A call
at address 41 is made exactly for the current path ticket. The answer
is stored directly and no indexed accumulator is published.
-/
namespace DFVS.Flat.GateMachine
open Cslib.WordRAM
open Induce (Mem)
open Indexed (Mask Code zero)
open Slots (BankAt Words GraphAt width)

variable {V : Type} {q p s j : ℕ} {key : V → ℕ} {d : Indexed.Data V}
  {M N : Mem} {W S T : Mask V}

def config (q : ℕ) (d : Indexed.Data V) (T : Mask V) (p s : ℕ) : Config :=
  ⟨q,d.vs.length,12*q+(d.vs.filter T).length,p,s⟩

def entry (M : Mem) (j : ℕ) : Bank := ⟨M,0,0,0,0,j+1,0,0⟩

theorem ready (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hp : p ≤ 2*q) (hs : s ≤ p) (T : Mask V) (j : ℕ) :
    Ready (config q d T p s) (bits q p j) key d := by
  refine ⟨hd,hn,hv,hp,hs,rfl,?_,le_max_left _ _,radix_fit _ _ _⟩
  have := List.length_filter_le T d.vs
  unfold Indexed.Data.vol at hv
  simp only [config]
  omega

theorem initial (g : Ready (config q d T p s) (bits q p j) key d) (hm : Words (width q) M) :
    ((entry M j).data (config q d T p s)).Bounded (bits q p j) := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) g.hv
  have hn := g.hv
  unfold Indexed.Data.vol at hn
  have lim := g.cursor.2
  have hp := g.hp
  have hs := g.hs
  have hw : Fits (bits q p j) (14*q) := g.fits
  simp only [config] at lim hp hs hn
  refine ⟨?_,fun i => (hm i).mono (le_max_left _ _)⟩
  intro r
  fin_cases r <;> simp only [entry,Bank.data,config] <;>
    first | exact rank_fit _ _ _ | exact fits_zero _ | (apply hw.of_le; simp; omega)

variable [Fintype V] [DecidableEq V]

def task (d : Indexed.Data V) (W S T : Mask V) (p s j : ℕ) :=
  d.enumSub (GateFilter.choose d W S T p s) (d.vs.filter T) zero (j+1,zero)

def cost (d : Indexed.Data V) (W S T : Mask V) (p s j : ℕ) :=
  startCost d T + 30*(task d W S T p s j).time + (9*d.vs.length+2)

theorem select_val (d : Indexed.Data V) (W S T : Mask V) (p s j : ℕ) :
    (d.select T (d.test W S T p s) j).val = (task d W S T p s j).val.2 := by
  change ((do
    let r ← d.subsets T (GateFilter.choose d W S T p s) (j+1,zero)
    pure r.2 : Code (Mask V))).val = _
  rw [Code.val_bind,Indexed.Data.subsets,Code.val_bind,Indexed.Data.val_list]
  rfl

theorem select_time (d : Indexed.Data V) (W S T : Mask V) (p s j : ℕ) :
    (d.select T (d.test W S T p s) j).time = (task d W S T p s j).time + 2*d.vs.length+4 := by
  change ((do
    let r ← d.subsets T (GateFilter.choose d W S T p s) (j+1,zero)
    pure r.2 : Code (Mask V))).time = _
  simp only [Code.time_bind,Code.time_pure,Indexed.Data.subsets,Code.val_bind,Indexed.Data.val_list,
    Indexed.Data.time_list,task]
  omega

theorem cost_le (d : Indexed.Data V) (W S T : Mask V) (p s j : ℕ) :
    cost d W S T p s j ≤ 30*(d.select T (d.test W S T p s) j).time := by
  have := start_le d T
  rw [cost,select_time]
  omega

structure Counted (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W S T : Mask V) (p s j : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  frame : Preserved q M N
  result : BankAt N key (d.select T (d.test W S T p s) j).val (7*q)
  empty : BankAt N key zero (6*q)
  initial : ((entry M j).data (config q d T p s)).Bounded (bits q p j)
  trace : let a := config q d T p s
    let w := bits q p j
    ∃ z t, Trace w a key d W S T 0 (entry M j) 40 z t ∧ z.mem = N ∧
      step w program (atPC a 40 z) = .halt 1 ∧ t+1 ≤ 30*(task d W S T p s j).time

theorem walk (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hp : p ≤ 2*q) (hs : s ≤ p) (W S : Mask V) (j : ℕ)
    {P : Mem} (h : Prepared q P M key d T) :
    ∃ N, Counted q M N key d W S T p s j := by
  let a := config q d T p s
  let w := bits q p j
  have g := ready hd hn hv hp hs T j
  have z0 : (d.card zero).val = 0 := by rw [hd.card,Indexed.read_zero]; rfl
  have start : Holds a w key d zero (j+1,zero) (entry M j) :=
    ⟨h.words,h.graph,h.candidate,z0.symm,rfl,h.answer,rank_fit _ _ _⟩
  obtain ⟨z,t,run,out,stable,done,le⟩ := loop g start (L := d.vs.filter T)
    le_rfl rfl h.keys (hd.verts.nodup.filter _) (fun _ _ => rfl) W S T
  have last : Run w a 28 z 40 z 1 ∧ step w program (atPC a 40 z) = .halt 1 := finish done
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  refine ⟨z.mem,out.words,out.graph,.high hq stable,?_,out.subset,initial g h.words,
    z,_,run.seq (.run last.1 (Slots.Keep.refl _ _ _)),rfl,last.2,?_⟩
  · rw [select_val]; exact out.answer
  · simp only [config] at le; unfold task; omega


structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W S T : Mask V) (p s j : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  frame : Preserved q M N
  result : BankAt N key (d.select T (d.test W S T p s) j).val 0
  trace : ∃ X Y, Prepared q M X key d T ∧ Counted q X Y key d W S T p s j ∧
    Scatter.Copied (width q) Y N key d (d.select T (d.test W S T p s) j).val q (8*q) (7*q) 0

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hp : p ≤ 2*q) (hs : s ≤ p) (hm : Words (width q) M)
    (hg : GraphAt M key d (8*q)) (W S T : Mask V) (j : ℕ) :
    ∃ N, Computed q M N key d W S T p s j := by
  obtain ⟨X,x⟩ := prepare hd hn hv hm hg T
  obtain ⟨Y,y⟩ := walk hd hn hv hp hs W S j x
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw : Fits (width q) (14*q) := (NetMasks.room hq).of_le (by omega)
  obtain ⟨N,n⟩ := Scatter.copy (t := 0) hd hn.lt hn.inj (.inr (by omega)) (.inr (by omega))
    (hw.of_le (by unfold Indexed.Data.vol at hv; omega)) (hw.of_le (by omega)) (hw.of_le (by omega))
    y.graph.diagonal y.result
  have f : Preserved q Y N := .high hq (fun i l _ => n.frame _ (.inr (by omega)))
  exact ⟨N,n.fits y.words (hw.of_le (by omega)),
    Block.HoldsList.frame y.graph (fun _ l _ => n.frame _ (.inr (by omega))),
    (x.frame.trans y.frame).trans f,n.written,X,Y,x,y,n⟩

end DFVS.Flat.GateMachine
