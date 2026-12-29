import LinkRows

/-!
# Two linked depth-first passes

The first root cursor is the start of the packed diagonal. The reverse
pass returns the start of the finish order in register 8. Both the
second tag reset and the forward call's setup preserve that register.
-/
namespace DFVS.Flat.LinkPivot
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Induce (Mem)
open Pivot (base)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {A : V → List V} {L : List V}
  {q k h r o : ℕ} {y z : Data 48} {N : Mem}

def revArgs : List (Arg 48) := [
  .bin .add 4 17 19, .copy 8 20, .copy 9 23, .const 10 11, .bin .mul 10 10 19,
  .bin .add 10 17 10]

def fwdArgs : List (Arg 48) := [
  .copy 4 17, .const 9 11, .bin .mul 9 9 19, .bin .add 9 17 9, .const 10 13,
  .bin .mul 10 10 19, .bin .add 10 17 10]

def passArgs : List (Arg 48) := [
  .const 0 0, .const 1 1, .const 2 2, .bin .sub 3 22 23, .bin .div 3 3 2, .bin .add 3 21 3,
  .const 5 6, .bin .mul 5 5 19, .bin .add 5 17 5, .bin .add 6 5 19, .copy 7 6,
  .const 11 0, .const 12 0, .const 13 0, .const 14 0, .const 15 0]

def passCall := Link.call (Layout.low (by decide : 15+2 ≤ 48)) passArgs SccStep.program 0 8

theorem pass_good : passCall.Good := Link.call_good _ _ SccStep.fixed.2 _ _

structure PassRegs (y : Data 48) (d : Indexed.Data V) (q k h r o : ℕ)
    : Prop extends Cursor y d q k where
  head : y.regs 4 = h
  root : y.regs 8 = r-2*d.vs.length
  stop : y.regs 9 = r
  out : y.regs 10 = o

theorem reverse (s : Cursor y d q k) (hq : 0 < q) :
    (Segment.assignments revArgs).RunsTo (width q) y (Arg.eval y revArgs) 6 ∧
      PassRegs (Arg.eval y revArgs) d q k (base q+q) (8*q+2*d.vs.length) (base q+11*q) := by
  have hi := Pivot.room hq
  have ok : Arg.Safe (width q) y revArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,revArgs,Function.update,s.volume,s.rows]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  have keep : Cursor (Arg.eval y revArgs) d q k := by
    apply s.frame (r := 0) (by decide)
    intro i hi _
    exact Arg.away _ _ _ (by simp [revArgs,Arg.dest]; omega)
  refine ⟨Segment.assign ok,keep,?_,?_,?_,?_⟩
  all_goals simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,revArgs,Function.update,s.volume,s.rows,
    s.diag,s.arcpos]

theorem forward (s : Cursor y d q k) (hq : 0 < q)
    (input : y.regs 8 = base q+11*q-2*d.vs.length) :
    (Segment.assignments fwdArgs).RunsTo (width q) y (Arg.eval y fwdArgs) 7 ∧
      PassRegs (Arg.eval y fwdArgs) d q k (base q) (base q+11*q) (base q+13*q) := by
  have hi := Pivot.room hq
  have ok : Arg.Safe (width q) y fwdArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,fwdArgs,Function.update,s.volume,s.rows]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  have keep : Cursor (Arg.eval y fwdArgs) d q k := by
    apply s.frame (r := 0) (by decide)
    intro i hi _
    exact Arg.away _ _ _ (by simp [fwdArgs,Arg.dest]; omega)
  refine ⟨Segment.assign ok,keep,?_,?_,?_,?_⟩
  all_goals simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,fwdArgs,Function.update,s.volume,s.rows,input]

set_option maxHeartbeats 750000 in
theorem pass [DecidableEq V] (s : PassRegs y d q k h r o) (hv : d.vol ≤ q)
    (hw : Words (width q) y.mem) (sp : SccStore.Space (width q) q (base q) h r o)
    (hl : L.length = d.vs.length)
    (p : SccPass.Done (width q) q (base q) h r o d.vs.length d.es.length key A L y.mem N) :
    ∃ z t, passCall.RunsTo (width q) y z t ∧
      t ≤ 18+2*SccPass.cost d.vs.length d.es.length ∧
      Cursor z d q k ∧ z.mem = N ∧
      z.regs 8 = SccPass.result L A d.vs.length d.es.length o := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := Pivot.room hq
  have ok : Arg.Safe (width q) y passArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,passArgs,Function.update,s.volume,s.rows,
      s.endpos,s.arcpos,s.size]
    unfold Indexed.Data.vol at hv
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := SccPass.entry q (base q) h r o d.vs.length d.es.length L y.mem
  have hx : x.data.Bounded (width q) := SccPass.initial sp hv hw L
  have reg (j : Fin 15) :
      (Arg.eval y passArgs).regs ((Layout.low (by decide : 15+2 ≤ 48)).reg j) = x.data.regs j := by
    fin_cases j <;> first | rfl | simp [x,SccPass.entry,SccStep.atPC,SccStep.Bank.data,
      SccStore.bank,RamScc.start,RamScc.blank,SccStore.top,SccStore.bottom,SccStore.tags,hl,
      Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,passArgs,Function.update,s.volume,s.rows,
      s.size,s.arcpos,s.endpos,s.root,s.head,s.stop,s.out] <;> omega
  obtain ⟨_,_,_,t,ht,go,stop⟩ := p.trace
  obtain ⟨z,run,val,hm,fr⟩ := Link.native (limit := 17) (by decide : 15+2 ≤ 48) (by decide)
    (by simp [passArgs,Arg.dest]) SccStep.fixed.2.2 ok hx reg rfl rfl go stop 8
  refine ⟨z,_,run,?_,s.toCursor.frame (by decide) fr,hm,val⟩
  rw [Link.ticks,show passArgs.length = 16 from rfl]
  omega

end DFVS.Flat.LinkPivot
