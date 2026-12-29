import GateResident

/-! # Returning the selected subset without external mask streams -/
namespace DFVS.Flat.GateResident
open Cslib.WordRAM
open Induce (Mem)
open Slots (BankAt width Keep stride)
open Indexed (Mask zero diff)
open MaskLoad (Setup move)
open Pivot (base)
open GateMachine (atPC program config entry bits task)
open CutLoad (big narrow)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {M N : Mem}
    {q p s j h b D : ℕ} {W C L T : Mask V}

def Prepared (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (T : Mask V) :=
  ∃ A B H L, CutLoad.Copy q M A key d T (23*q) 0 ∧
    Reinsert.Extracted (width q) A B key d T (8*q) 0 (12*q) ∧
    SccReset.Cleared (width q) q (base q) B H key d ∧
    CutLoad.Copy q H L key d zero (base q+6*q) (6*q) ∧ CutLoad.Copy q L N key d zero (base q+6*q) (7*q)

theorem prepare (k : Setup q M key d) (t : BankAt M key T (23*q))
    (a : GateMachine.Prepared q M N key d T) : Prepared q M N key d T := by
  obtain ⟨A,B,H,L,x,r,f,i,o⟩ := a.trace
  have := big k.hq
  exact ⟨A,B,H,L,move k x (by omega) t (.inr (by omega)) (by omega),r,f,i,o⟩

variable [DecidableEq V] [Fintype V]

structure Run (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W C L T : Mask V) (p s j : ℕ) : Prop where
  words : Slots.Words (width q) N
  initial : ((entry M j).data (config q d T p s)).Bounded (bits q p j)
  result : BankAt N key (d.select T (d.test W (diff L C) T p s) j).val (7*q)
  trace : let a := config q d T p s
    let w := bits q p j
    ∃ z t, Trace w a key d W C L T 0 (entry M j) 40 z t ∧ z.mem = N ∧
      step w program (atPC a 40 z) = .halt 1 ∧ t+1 ≤ 30*(task d W (diff L C) T p s j).time

theorem Run.link {Q : Program .standard 17} (f : Run q M N key d W C L T p s j)
    (wk : Handles Q (bits q p j) (config q d T p s) key d W C L T) :
    let a := config q d T p s
    let w := bits q p j
    ∃ z t, z.mem = N ∧ Runs w (program++Q) (atPC a 0 (entry M j)) (atPC a 40 z) t ∧
      Executes w (program++Q) (atPC a 0 (entry M j)) 1 (t+1) ∧
      t+1 ≤ 30*(task d W (diff L C) T p s j).time := by
  obtain ⟨z,t,g,last,_,le⟩ := f.trace
  obtain ⟨n,lt,trace⟩ := g.link wk
  refine ⟨z,n,last,trace,Executes.of_runs trace (Executes.halt ?_),by omega⟩
  exact step_halt (s := atPC (config q d T p s) 40 z) (i := 1)
    ((List.getElem?_append_left (show 40 < program.length by decide)).trans rfl)

def Selected (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W C L T : Mask V) (p s j : ℕ) :=
  ∃ X Y, Prepared q M X key d T ∧ Run q X Y key d W C L T p s j ∧
    CutLoad.Copy q Y N key d (d.select T (d.test W (diff L C) T p s) j).val (7*q) 0

theorem select (k : Setup q M key d) (i : Inputs q M key W C L T)
    (f : GateMachine.Computed q M N key d W (diff L C) T p s j) :
    Selected q M N key d W C L T p s j := by
  obtain ⟨X,Y,x,y,r⟩ := f.trace
  have a := i.frame k.hn (narrow k.hq x.frame.keep)
  obtain ⟨z,t,g,last,halt,le⟩ := y.trace
  obtain ⟨e,_⟩ := replay k.hn k.hq (le_max_left _ _) a y.initial g
  exact ⟨X,Y,prepare k i.t x,⟨y.words,y.initial,y.result,z,t,e,last,halt,le⟩,r⟩

structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W C L T : Mask V) (h b D s j : ℕ) : Prop where
  output : Setup q N key d
  keep : Keep M N (stride q) (42*(q*q))
  result : BankAt N key (d.traceChoice W C L T h b D s j).val 0
  trace : ∃ P, CutLoad.Copy q M P key d T (23*q) 0 ∧
    CheckMask.Checked (width q) q 0 0 q P key d T T ∧
    (if (d.card T).val ≤ h ∧ D+s ≤ h+b then
      let r := (d.isolate C).val
      ∃ X Y, CutLoad.Archive q P X key d C ∧
        Selected q X Y key r W C L T (D+s) s j ∧ CutStage.Closed q Y N key d
    else Pool.Finish q P N key d none)

theorem refineResult (k : Setup q M key d) (i : Inputs q M key W C L T)
    (f : GatePool.Computed q M N key d W C L T h b D s j) :
    Computed q M N key d W C L T h b D s j := by
  obtain ⟨P,v,g⟩ := f.trace
  have := big k.hq
  refine ⟨⟨k.hd,k.hn,k.hv,f.words,f.graph⟩,f.keep,f.result,P,
    move k v.trace.1 (by omega) i.t (.inr (by omega)) (by omega),v.trace.2,?_⟩
  by_cases e : (d.card T).val ≤ h ∧ D+s ≤ h+b
  · rw [if_pos e] at g ⊢
    obtain ⟨X,Y,a,t,r⟩ := g
    have z := i.frame k.hn (narrow k.hq v.stable.keep)
    have o := z.frame k.hn (narrow k.hq a.keep)
    exact ⟨X,Y,CutLoad.archive ⟨k.hd,k.hn,k.hv,v.words,v.graph⟩ z.c a,
      select ⟨k.hd.isolate C,k.hn,(d.isolate_vol C).trans k.hv,a.words,a.graph⟩ o t,r⟩
  · rw [if_neg e] at g ⊢
    exact g

theorem execute (k : Setup q M key d) (i : Inputs q M key W C L T)
    (hh : h ≤ q) (hb : b ≤ q) (D s j : ℕ) :
    ∃ N, Computed q M N key d W C L T h b D s j := by
  obtain ⟨N,f⟩ := GatePool.execute k.hd k.hn k.hv hh hb k.hm k.hg W C L T D s j
  exact ⟨N,refineResult k i f⟩

end DFVS.Flat.GateResident
