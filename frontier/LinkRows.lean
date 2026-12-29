import LinkCall
import Pivot

/-!
# Linked SCC row construction and tag reset

The register convention at a split preserves the graph cursors, volume,
budget and both control parameters. Register 17 becomes the SCC base.
The SCC and pivot workers use only registers below it.
-/
namespace DFVS.Flat.LinkPivot
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words GraphAt)
open Induce (Mem)
open Pivot (base)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ}
  {q k : ℕ} {y z : Data 48} {N : Mem}

structure Params (y : Data 48) (d : Indexed.Data V) (q k : ℕ) : Prop where
  budget : y.regs 18 = k
  volume : y.regs 19 = q
  diag : y.regs 20 = 8*q
  size : y.regs 21 = 2*d.vs.length
  endpos : y.regs 22 = 8*q+2*d.vs.length+2*d.es.length
  arcpos : y.regs 23 = 8*q+2*d.vs.length
  exponent : y.regs 24 = width q
  ctrl : y.regs 25 = 2*2^width q

structure Cursor (y : Data 48) (d : Indexed.Data V) (q k : ℕ)
    : Prop extends Params y d q k where
  rows : y.regs 17 = base q

theorem Cursor.frame {r : Fin 48} (s : Cursor y d q k) (hr : r.val < 17)
    (a : ∀ i : Fin 48, 17 ≤ i.val → i ≠ r → z.regs i = y.regs i) : Cursor z d q k := by
  have keep (i : Fin 48) (hi : 17 ≤ i.val) := a i hi (by omega)
  exact ⟨⟨(keep 18 (by decide)).trans s.budget,(keep 19 (by decide)).trans s.volume,
    (keep 20 (by decide)).trans s.diag,(keep 21 (by decide)).trans s.size,
    (keep 22 (by decide)).trans s.endpos,(keep 23 (by decide)).trans s.arcpos,
    (keep 24 (by decide)).trans s.exponent,(keep 25 (by decide)).trans s.ctrl⟩,
    (keep 17 (by decide)).trans s.rows⟩

def initArgs : List (Arg 48) := [
  .const 17 43, .bin .mul 0 19 19, .bin .mul 17 17 0]

theorem init (s : Params y d q k) (hq : 0 < q) :
    (Segment.assignments initArgs).RunsTo (width q) y (Arg.eval y initArgs) 3 ∧
    Cursor (Arg.eval y initArgs) d q k := by
  have hi := Pivot.room hq
  have hpos : 0 < q*q := Nat.mul_pos hq hq
  have ok : Arg.Safe (width q) y initArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,initArgs,Function.update,s.volume]
    unfold base at hi
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  refine ⟨Segment.assign ok,⟨s.budget,s.volume,s.diag,s.size,s.endpos,s.arcpos,
    s.exponent,s.ctrl⟩,?_⟩
  simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,initArgs,Function.update,s.volume,base]

def rowArgs : List (Arg 48) := [
  .const 0 0, .const 1 1, .copy 2 20, .copy 3 23, .copy 4 22, .copy 5 17,
  .bin .add 6 5 19, .bin .add 7 19 19, .bin .add 8 7 7, .bin .add 7 5 7,
  .bin .add 8 5 8, .const 9 0, .const 10 0, .const 11 0, .const 12 0, .const 13 0]

def rowCall := Link.call (Layout.low (by decide : 13+2 ≤ 48)) rowArgs SccRows.program 0 0

theorem row_good : rowCall.Good := Link.call_good _ _ SccRows.fixed.2 _ _

set_option maxHeartbeats 700000 in
theorem rows [DecidableEq V] (s : Cursor y d q k) (hv : d.vol ≤ q)
    (hw : Words (width q) y.mem) (h : SccRows.Built (width q) q (base q) y.mem N key d) :
    ∃ z, rowCall.RunsTo (width q) y z (18+2*SccRows.cost d) ∧
      Cursor z d q k ∧ z.mem = N := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := Pivot.room hq
  have ok : Arg.Safe (width q) y rowArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,rowArgs,Function.update,s.volume,s.rows]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := (SccRows.entry y.mem d q (base q)).data
  have hx : x.Bounded (width q) :=
    SccRows.bounded hv hw (hi.of_le (by omega)) (Pivot.low hq) (.refl _)
  have reg (j : Fin 13) :
      (Arg.eval y rowArgs).regs ((Layout.low (by decide : 13+2 ≤ 48)).reg j) = x.regs j := by
    fin_cases j <;> first | rfl | simp [x,SccRows.entry,SccRows.Bank.data,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,rowArgs,Function.update,s.volume,s.rows,s.diag,s.arcpos,
      s.endpos] <;> omega
  obtain ⟨a,go,mem,_,_⟩ := h.trace
  have stop : step (width q) SccRows.program ⟨29,a.data⟩ = .halt 1 :=
    step_halt (s := ⟨29,a.data⟩) (i := 1) rfl
  obtain ⟨z,run,_,hm,fr⟩ := Link.native (limit := 17) (by decide : 13+2 ≤ 48) (by decide)
    (by simp [rowArgs,Arg.dest]) SccRows.fixed.2.2 ok hx reg rfl rfl go stop 0
  rw [Link.ticks,show rowArgs.length = 16 from rfl,show 16+2*(9*d.vs.length+20*d.es.length+2+1)+2 =
    18+2*SccRows.cost d by unfold SccRows.cost; omega] at run
  exact ⟨z,run,s.frame (by decide) fr,hm.trans mem⟩

def resetArgs : List (Arg 48) := [
  .const 0 0, .const 1 2, .copy 2 20, .copy 3 23, .const 4 6, .bin .mul 4 4 19,
  .bin .add 4 17 4, .const 5 0, .const 6 0]

def resetCall := Link.call (Layout.low (by decide : 6+2 ≤ 48)) resetArgs SccReset.program 0 0

theorem reset_good : resetCall.Good := Link.call_good _ _ SccReset.fixed.2 _ _

theorem reset (s : Cursor y d q k) (hv : d.vol ≤ q)
    (hw : Words (width q) y.mem) (h : SccReset.Cleared (width q) q (base q) y.mem N key d) :
    ∃ z, resetCall.RunsTo (width q) y z (11+2*SccReset.cost d) ∧
      Cursor z d q k ∧ z.mem = N ∧ z.regs 8 = y.regs 8 := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := Pivot.room hq
  have ok : Arg.Safe (width q) y resetArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,resetArgs,Function.update,s.volume,s.rows]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := (SccReset.entry y.mem q (base q) d).data
  have hx : x.Bounded (width q) :=
    SccReset.bounded hv hw (hi.of_le (by omega)) (Pivot.low hq) (.refl _)
  have reg (j : Fin 6) :
      (Arg.eval y resetArgs).regs ((Layout.low (by decide : 6+2 ≤ 48)).reg j) = x.regs j := by
    fin_cases j <;> first | rfl | simp [x,SccReset.entry,SccReset.regs,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,resetArgs,Function.update,s.volume,s.rows,s.diag,s.arcpos]
  obtain ⟨a,go⟩ := h.trace
  let t := SccReset.regs N (8*q+2*d.vs.length) (8*q+2*d.vs.length) (base q+6*q) a
  have stop : step (width q) SccReset.program ⟨6,t⟩ = .halt 0 :=
    step_halt (s := ⟨6,t⟩) (i := 0) rfl
  obtain ⟨z,run,_,hm,fr⟩ := Link.native (limit := 8) (by decide : 6+2 ≤ 48) (by decide)
    (by simp [resetArgs,Arg.dest]) SccReset.fixed.2.2 ok hx reg rfl rfl go stop 0
  rw [Link.ticks,show resetArgs.length = 9 from rfl,show 9+2*(6*d.vs.length+1+1)+2 =
    11+2*SccReset.cost d by unfold SccReset.cost; omega] at run
  exact ⟨z,run,s.frame (r := 0) (by decide) (fun i hi => fr i (by omega)),hm,fr 8 (by decide) (by decide)⟩

end DFVS.Flat.LinkPivot
