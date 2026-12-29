import LinkPass

/-!
# The linked, six-call search for a pivot

The final register contains exactly the return word of the arc scan.
The two pass lengths are the actual numbers of instructions from the
depth-first traces. All other charges in this fragment are exact.
-/
namespace DFVS.Flat.LinkPivot
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words GraphAt)
open Induce (Mem)
open Pivot (base)

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ}
  {q k : ℕ} {y : Data 48} {N : Mem}

def scanArgs : List (Arg 48) := [
  .const 0 0, .const 1 1, .copy 2 23, .copy 3 22, .const 4 6, .bin .mul 4 4 19,
  .bin .add 4 17 4, .const 5 0, .const 6 0, .const 7 0, .const 8 0]

def scanCall := Link.call (Layout.low (by decide : 8+2 ≤ 48)) scanArgs PivotScan.program 0 9

theorem scan_good : scanCall.Good := Link.call_good _ _ PivotScan.fixed.2 _ _

open private PivotScan.regs from PivotScan in
theorem scan (s : Cursor y d q k) (hv : d.vol ≤ q)
    (h : PivotScan.Scanned (width q) y.mem key d q (base q+6*q)) :
    ∃ z, scanCall.RunsTo (width q) y z (13+2*PivotScan.cost d) ∧
      Cursor z d q k ∧ z.mem = y.mem ∧
      z.regs 9 = PivotScan.encode key (d.pivot Indexed.zero).val := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := Pivot.room hq
  have ok : Arg.Safe (width q) y scanArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,scanArgs,Function.update,s.volume,s.rows]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := PivotScan.entry y.mem d q (base q+6*q)
  have reg (j : Fin 8) :
      (Arg.eval y scanArgs).regs ((Layout.low (by decide : 8+2 ≤ 48)).reg j) = x.regs j := by
    fin_cases j <;> first | rfl | simp [x,PivotScan.entry,PivotScan.regs,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,scanArgs,Function.update,s.volume,s.rows,s.arcpos,s.endpos]
  obtain ⟨a,t,go,mem,stop,eq⟩ := h.trace
  obtain ⟨z,run,val,hm,fr⟩ := Link.native (limit := 17) (by decide : 8+2 ≤ 48) (by decide)
    (by simp [scanArgs,Arg.dest]) PivotScan.fixed.2.2 ok h.start reg rfl rfl go stop 9
  rw [Link.ticks,show scanArgs.length = 11 from rfl,eq,show 11+2*PivotScan.cost d+2 =
    13+2*PivotScan.cost d by omega] at run
  exact ⟨z,run,s.frame (by decide) fr,hm.trans mem,val⟩

def pivot :=
  let beginRows := ((Segment.assignments initArgs).seq rowCall).seq resetCall
  let backwards := (beginRows.seq (Segment.assignments revArgs)).seq passCall
  let forwards := ((backwards.seq resetCall).seq (Segment.assignments fwdArgs)).seq passCall
  forwards.seq scanCall

theorem good : pivot.Good := by
  have a := ((Segment.assignments_good initArgs).seq row_good).seq reset_good
  have b := (a.seq (Segment.assignments_good revArgs)).seq pass_good
  exact (((b.seq reset_good).seq (Segment.assignments_good fwdArgs)).seq pass_good).seq scan_good

theorem size : pivot.size = 361 := rfl

def cost (d : Indexed.Data V) := 2*Pivot.charge d + 105

open private Pivot.reverseSpace Pivot.forwardSpace from Pivot in
theorem simulate (s : Params y d q k) (hd : d.Valid) (hv : d.vol ≤ q)
    (hw : Words (width q) y.mem) (p : Pivot.Computed q y.mem N key d) :
    ∃ z t, pivot.RunsTo (width q) y z t ∧ t ≤ cost d ∧
      Cursor z d q k ∧ z.mem = N ∧
      z.regs 9 = PivotScan.encode key (d.pivot Indexed.zero).val := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  obtain ⟨A,B,C,D,ra,rb,rc,rd,re,rf⟩ := p.trace
  obtain ⟨initRun,h⟩ := init s hq
  obtain ⟨a,runA,ha,memA⟩ := rows h hv hw ra
  subst A
  obtain ⟨b,runB,hb,memB,_⟩ := reset ha hv ra.words rb
  subst B
  obtain ⟨revRun,r⟩ := reverse hb hq
  obtain ⟨c,l,runC,lc,hc,memC,ptr⟩ := pass r hv rb.words (Pivot.reverseSpace hv) rfl rc
  subst C
  obtain ⟨e,runD,he,memD,save⟩ := reset hc hv rc.words rd
  subst D
  have hl := Pivot.roots_length hd
  have cursor : e.regs 8 = base q+11*q-2*d.vs.length := by
    rw [save,ptr]
    change base q+11*q-2*(Pivot.roots d).length = _
    rw [hl]
  obtain ⟨fwdRun,f⟩ := forward he hq cursor
  obtain ⟨g,l',runE,le',hg,memE,_⟩ := pass f hv rd.words (Pivot.forwardSpace hq) hl re
  subst N
  obtain ⟨z,runF,hz,memF,val⟩ := scan hg hv rf
  have atB := (initRun.seq runA).seq runB
  have atC := (atB.seq revRun).seq runC
  have atE := ((atC.seq runD).seq fwdRun).seq runE
  refine ⟨z,_,atE.seq runF,?_,hz,memF,val⟩
  unfold cost Pivot.charge
  omega

theorem execute (s : Params y d q k) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hw : Words (width q) y.mem) (hg : GraphAt y.mem key d (8*q)) :
    ∃ z t, pivot.RunsTo (width q) y z t ∧ t ≤ cost d ∧
      Cursor z d q k ∧ Pivot.Computed q y.mem z.mem key d ∧
      z.regs 9 = PivotScan.encode key (d.pivot Indexed.zero).val := by
  obtain ⟨N,p⟩ := Pivot.execute hd hn hv hw hg
  obtain ⟨z,t,go,le,hz,rfl,v⟩ := simulate s hd hv hw p
  exact ⟨z,t,go,le,hz,p,v⟩

omit [Fintype V] in
theorem time_le (d : Indexed.Data V) :
    cost d ≤ 218*d.vs.length+150*d.es.length+131 := by
  have := Pivot.charge_detail d
  unfold cost
  omega

end DFVS.Flat.LinkPivot
