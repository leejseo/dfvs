import LinkFlow
import LinkPass
import Residual

/-!
# Reusing the linked SCC scans on residual tables

The row, reset and DFS workers of the pivot fragment do not depend on
the choice of graph base. Here the row limit is first the exact end
of the emitted residual edges, then a separate limit for the safe DFS
clock with two possible residual edges per original wire.
-/
namespace DFVS.Flat.LinkRanks
open Cslib.WordRAM
open Link (Arg Layout Segment)
open LinkFlow (Keeps)
open Induce (Mem)
open Slots (Words)
open LinkPivot (rowArgs rowCall resetArgs resetCall passArgs passCall revArgs fwdArgs)

variable {V E : Type} {vs : List V} {es : List (V × V)} {A : V → List V} {L : List E}
  {g : Flow.Network V E} {f : E → ℕ} {key : V → ℕ}
  {w q b i n m h r o : ℕ} {y z : Data 48} {N : Mem}

structure AtRows (y : Data 48) (q b i n m : ℕ) : Prop where
  rows : y.regs 17 = b
  volume : y.regs 19 = q
  diag : y.regs 20 = i
  size : y.regs 21 = 2*n
  endpos : y.regs 22 = i+2*n+2*m
  arcpos : y.regs 23 = i+2*n

def Same (y z : Data 48) := ∀ r : Fin 48, 17 ≤ r.val → z.regs r = y.regs r

theorem Same.high (a : Same y z) : Keeps y z := fun i h => a i (by omega)

theorem AtRows.frame (s : AtRows y q b i n m) (a : Same y z) : AtRows z q b i n m :=
  ⟨(a 17 (by decide)).trans s.rows,(a 19 (by decide)).trans s.volume,
    (a 20 (by decide)).trans s.diag,(a 21 (by decide)).trans s.size,
    (a 22 (by decide)).trans s.endpos,(a 23 (by decide)).trans s.arcpos⟩

theorem Same.trans {t : Data 48} (a : Same y z) (b : Same z t) : Same y t :=
  fun i h => (b i h).trans (a i h)

set_option maxHeartbeats 650000 in
theorem rows [DecidableEq V] (s : AtRows y q b i vs.length es.length) (hq : 0 < q)
    (hm : Words w y.mem) (hi : Fits w (b+13*q)) (lim : i+2*vs.length+2*es.length ≤ b)
    (h : ResidualRows.Built w q b i y.mem N key vs es) :
    ∃ z, rowCall.RunsTo w y z (18+2*ResidualRows.cost vs es) ∧ Same y z ∧ z.mem = N := by
  have ok : Arg.Safe w y rowArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,rowArgs,Function.update,s.volume,s.rows]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := (ResidualRows.entry y.mem vs es q b i).data
  have hx : x.Bounded w :=
    ResidualRows.bounded h.pos hm (hi.of_le (by omega)) lim (.refl _)
  have reg (j : Fin 13) :
      (Arg.eval y rowArgs).regs ((Layout.low (by decide : 13+2 ≤ 48)).reg j) = x.regs j := by
    fin_cases j <;> first | rfl | simp [x,ResidualRows.entry,SccRows.Bank.data,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,rowArgs,Function.update,s.volume,s.rows,s.diag,s.arcpos,
      s.endpos] <;> omega
  obtain ⟨a,go,mem,_,_⟩ := h.trace
  have stop : step w SccRows.program ⟨29,a.data⟩ = .halt 1 :=
    step_halt (s := ⟨29,a.data⟩) (i := 1) rfl
  obtain ⟨z,run,_,hm,fr⟩ := Link.native (limit := 17) (by decide : 13+2 ≤ 48) (by decide)
    (by simp [rowArgs,Arg.dest]) SccRows.fixed.2.2 ok hx reg rfl rfl go stop 0
  rw [Link.ticks,show rowArgs.length = 16 from rfl,show 16+2*(9*vs.length+20*es.length+2+1)+2 =
    18+2*ResidualRows.cost vs es by unfold ResidualRows.cost; omega] at run
  exact ⟨z,run,fun u h => fr u h (by omega),hm.trans mem⟩

theorem reset (s : AtRows y q b i vs.length m) (hq : 0 < q)
    (hi : Fits w (b+13*q)) (h : ResidualPass.Cleared w q b i y.mem N key vs) :
    ∃ z, resetCall.RunsTo w y z (11+2*(6*vs.length+2)) ∧
      Same y z ∧ z.mem = N ∧ z.regs 8 = y.regs 8 := by
  have ok : Arg.Safe w y resetArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,resetArgs,Function.update,s.volume,s.rows]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := (ResidualPass.entry y.mem vs q b i).data
  have reg (j : Fin 6) :
      (Arg.eval y resetArgs).regs ((Layout.low (by decide : 6+2 ≤ 48)).reg j) = x.regs j := by
    fin_cases j <;> first | rfl | simp [x,ResidualPass.entry,SccReset.regs,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,resetArgs,Function.update,s.volume,s.rows,s.diag,s.arcpos]
  obtain ⟨a,go⟩ := h.trace
  let t := SccReset.regs N (i+2*vs.length) (i+2*vs.length) (b+6*q) a
  have stop : step w SccReset.program ⟨6,t⟩ = .halt 0 :=
    step_halt (s := ⟨6,t⟩) (i := 0) rfl
  obtain ⟨z,run,_,hm,fr⟩ := Link.native (limit := 8) (by decide : 6+2 ≤ 48) (by decide)
    (by simp [resetArgs,Arg.dest]) SccReset.fixed.2.2 ok h.initial reg rfl rfl go stop 0
  rw [Link.ticks,show resetArgs.length = 9 from rfl,show 9+2*(6*vs.length+1+1)+2 =
    11+2*(6*vs.length+2) by omega] at run
  exact ⟨z,run,fun u h => fr u (by omega) (by omega),hm,fr 8 (by decide) (by decide)⟩

structure PassRegs (y : Data 48) (q b i n m h r o : ℕ) : Prop extends AtRows y q b i n m where
  head : y.regs 4 = h
  root : y.regs 8 = r-2*n
  stop : y.regs 9 = r
  out : y.regs 10 = o

theorem reverse (s : AtRows y q b i n m) (hq : 0 < q) (hi : Fits w (b+13*q)) :
    (Segment.assignments revArgs).RunsTo w y (Arg.eval y revArgs) 6 ∧
      PassRegs (Arg.eval y revArgs) q b i n m (b+q) (i+2*n) (b+11*q) ∧ Same y (Arg.eval y revArgs) := by
  have ok : Arg.Safe w y revArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,revArgs,Function.update,s.volume,s.rows]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  have keep : Same y (Arg.eval y revArgs) :=
    fun j hj => Arg.away _ _ _ (by simp [revArgs,Arg.dest]; omega)
  refine ⟨Segment.assign ok,⟨s.frame keep,?_,?_,?_,?_⟩,keep⟩
  all_goals simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,revArgs,Function.update,s.volume,s.rows,
    s.diag,s.arcpos]

theorem forward (s : AtRows y q b i n m) (hq : 0 < q) (hi : Fits w (b+13*q))
    (input : y.regs 8 = b+11*q-2*n) :
    (Segment.assignments fwdArgs).RunsTo w y (Arg.eval y fwdArgs) 7 ∧
      PassRegs (Arg.eval y fwdArgs) q b i n m b (b+11*q) (b+13*q) ∧ Same y (Arg.eval y fwdArgs) := by
  have ok : Arg.Safe w y fwdArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,fwdArgs,Function.update,s.volume,s.rows]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  have keep : Same y (Arg.eval y fwdArgs) :=
    fun j hj => Arg.away _ _ _ (by simp [fwdArgs,Arg.dest]; omega)
  refine ⟨Segment.assign ok,⟨s.frame keep,?_,?_,?_,?_⟩,keep⟩
  all_goals simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,fwdArgs,Function.update,s.volume,s.rows,input]

set_option maxHeartbeats 750000 in
theorem pass [DecidableEq V] (s : PassRegs y q b i n m h r o) (hv : n+m+1 ≤ q)
    (hw : Words w y.mem) (sp : SccStore.Space w q b h r o)
    (hl : vs.length = n) (p : SccPass.Done w q b h r o n m key A vs y.mem N) :
    ∃ z t, passCall.RunsTo w y z t ∧ t ≤ 18+2*SccPass.cost n m ∧
      Same y z ∧ z.mem = N ∧ z.regs 8 = SccPass.result vs A n m o := by
  have hi := sp.room
  have endSpace := sp.endSpace
  have ok : Arg.Safe w y passArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,passArgs,Function.update,s.volume,s.rows,
      s.endpos,s.arcpos,s.size]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := SccPass.entry q b h r o n m vs y.mem
  have hx : x.data.Bounded w := SccPass.initial sp hv hw vs
  have reg (j : Fin 15) :
      (Arg.eval y passArgs).regs ((Layout.low (by decide : 15+2 ≤ 48)).reg j) = x.data.regs j := by
    fin_cases j <;> first | rfl | simp [x,SccPass.entry,SccStep.atPC,SccStep.Bank.data,
      SccStore.bank,RamScc.start,RamScc.blank,SccStore.top,SccStore.bottom,SccStore.tags,hl,
      Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,passArgs,Function.update,s.volume,s.rows,
      s.size,s.arcpos,s.endpos,s.root,s.head,s.stop,s.out] <;> omega
  obtain ⟨_,_,_,t,ht,go,stop⟩ := p.trace
  obtain ⟨z,run,val,hm,fr⟩ := Link.native (limit := 17) (by decide : 15+2 ≤ 48) (by decide)
    (by simp [passArgs,Arg.dest]) SccStep.fixed.2.2 ok hx reg rfl rfl go stop 8
  refine ⟨z,_,run,?_,fun u h => fr u h (by omega),hm,val⟩
  rw [Link.ticks,show passArgs.length = 16 from rfl]
  omega

def searches :=
  let first := (resetCall.seq (Segment.assignments revArgs)).seq passCall
  ((first.seq resetCall).seq (Segment.assignments fwdArgs)).seq passCall

theorem good : searches.Good := by
  have a := (LinkPivot.reset_good.seq (Segment.assignments_good revArgs)).seq LinkPivot.pass_good
  exact ((a.seq LinkPivot.reset_good).seq (Segment.assignments_good fwdArgs)).seq LinkPivot.pass_good

theorem measured [Fintype V] [Fintype E] [DecidableEq V]
    (s : AtRows y q b i vs.length (2*L.length))
    (hv : RamFlow.Enum vs) (he : RamFlow.Enum L) (hq : vs.length+2*L.length+1 ≤ q)
    (hb : 0 < b) (hi : i+2*vs.length ≤ b) (hw : Fits w (b+13*q))
    (done : ResidualPass.Done w q b i y.mem N key g f vs L) :
    ∃ z t, searches.RunsTo w y z t ∧ t ≤ 71+2*ResidualPass.cost vs L ∧ Same y z ∧ z.mem = N := by
  have pos : 0 < q := by omega
  have rev : SccStore.Space w q b (b+q) (i+2*vs.length) (b+11*q) :=
    ⟨hb,by omega,by unfold SccStore.tags; omega,hw.of_le (by omega),
      .inl (by unfold SccStore.tags; omega),by omega,le_rfl⟩
  have fwd : SccStore.Space w q b b (b+11*q) (b+13*q) :=
    ⟨hb,le_rfl,by unfold SccStore.tags; omega,hw,.inr le_rfl,by omega,by omega⟩
  have len : (ResidualPass.roots g f vs L).length = vs.length :=
    (RamScc.passes hv.length (RamScc.residualRows g f he.length hv he)).2.1
  obtain ⟨X,Y,Z,a,x,c,v⟩ := done.trace
  obtain ⟨_,runA,frA,memA,_⟩ := reset s pos hw a
  subst X
  obtain ⟨rr,ra,frR⟩ := reverse (s.frame frA) pos hw
  obtain ⟨u,t,runB,leB,frB,memB,ptr⟩ := pass ra hq a.words rev rfl x
  subst Y
  have untilB := (frA.trans frR).trans frB
  obtain ⟨z,runC,frC,memC,keep⟩ := reset (s.frame untilB) pos hw c
  subst Z
  have input : z.regs 8 = b+11*q-2*vs.length := by
    rw [keep,ptr]
    change b+11*q-2*(ResidualPass.roots g f vs L).length = _
    rw [len]
  obtain ⟨ff,fa,frF⟩ := forward (s.frame (untilB.trans frC)) pos hw input
  obtain ⟨p,t',runD,leD,frD,memD,_⟩ := pass fa hq c.words fwd len v
  have run := ((((runA.seq rr).seq runB).seq runC).seq ff).seq runD
  refine ⟨p,_,run,?_,((untilB.trans frC).trans frF).trans frD,memD⟩
  unfold ResidualPass.cost
  omega

end DFVS.Flat.LinkRanks
