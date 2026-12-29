import LinkRanks
import LinkPivot

/-! # Running a pivot on a graph held above the parent records

The input cursors are those returned by the restriction scan. None
of the graph records has to be moved back over the original graph.
-/
namespace DFVS.Flat.LinkSubgraph
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (Words GraphAt WritesIn)
open SccStore (Space vector)
open SccBase (tables rank)
open LinkPivot (scanArgs scanCall)
open LinkRanks (Same AtRows)
open Induce (Mem)

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
  {q b i w : ℕ} {key : V → ℕ} {x y z : Data 48} {M N : Mem}

def test := (LinkPivot.rowCall.seq LinkRanks.searches).seq scanCall

theorem good : test.Good := (LinkPivot.row_good.seq LinkRanks.good).seq LinkPivot.scan_good

open private PivotScan.regs PivotScan.loop from PivotScan in
theorem scan (s : AtRows y q b i d.vs.length d.es.length)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hw : Words w y.mem)
    (hi : Fits w (b+13*q)) (lim : i+2*d.vs.length+2*d.es.length ≤ b)
    (hg : GraphAt y.mem key d i) (hr : ∀ v, y.mem (b+6*q+key v) = rank d v+1) :
    ∃ z, scanCall.RunsTo w y z (13+2*PivotScan.cost d) ∧
      Same y z ∧ z.mem = y.mem ∧ z.regs 9 = PivotScan.encode key (d.pivot Indexed.zero).val := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have ok : Arg.Safe w y scanArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,scanArgs,Function.update,s.volume,s.rows]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let j := i+2*d.vs.length
  let u := j+2*d.es.length
  let f := PivotScan.regs y.mem j u (b+6*q) 0 0 0
  have hx : f.Bounded w := by
    refine ⟨?_,hw⟩
    intro r
    fin_cases r <;> apply hi.of_le <;> simp [f,PivotScan.regs,u,j] <;> omega
  have reg (r : Fin 8) :
      (Arg.eval y scanArgs).regs ((Layout.low (by decide : 8+2 ≤ 48)).reg r) = f.regs r := by
    fin_cases r <;> first | rfl | simp [f,PivotScan.regs,u,j,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,scanArgs,Function.update,s.volume,s.rows,s.arcpos,s.endpos]
  have arcs := (Block.holdsList_append_iff.mp hg).2
  rw [Induce.length_vertices] at arcs
  obtain ⟨a,t,go,mem,stop,eq⟩ := PivotScan.loop (rank d) d.es hn
    (hi.of_le (by omega)) (hi.of_le (show u ≤ _ by unfold u j; omega)) rfl arcs hr 0 0 0
  rw [PivotScan.pivot_eq hd] at stop
  obtain ⟨z,run,val,hm,fr⟩ := Link.native (limit := 17) (by decide : 8+2 ≤ 48) (by decide)
    (by simp [scanArgs,Arg.dest]) PivotScan.fixed.2.2 ok hx reg rfl rfl go stop 9
  rw [Link.ticks,show scanArgs.length = 11 from rfl,eq,
    show 11+2*PivotScan.ticks (rank d) d.es+2 =
      13+2*PivotScan.cost d by unfold PivotScan.cost; omega] at run
  exact ⟨z,run,fun a h => fr a h (by omega),hm.trans mem,val⟩

structure Done (w q b : ℕ) (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ) : Prop where
  words : Words w z.mem
  frame : WritesIn y.mem z.mem b (b+13*q)
  same : Same y z
  pivot : z.regs 9 = PivotScan.encode key (d.pivot Indexed.zero).val

set_option maxHeartbeats 1150000 in
theorem execute (s : AtRows y q b i d.vs.length d.es.length)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hw : Words w y.mem)
    (hb : 0 < b) (hi : Fits w (b+13*q)) (lim : i+2*d.vs.length+2*d.es.length ≤ b)
    (hg : GraphAt y.mem key d i) :
    ∃ z t, test.RunsTo w y z t ∧ t ≤ 102+2*Pivot.charge d ∧ Done w q b y z d key := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  let n := d.vs.length
  let m := d.es.length
  have small : n+m+1 ≤ q := hv
  have lim' : i+2*n+2*m ≤ b := lim
  have rev : Space w q b (b+q) (i+2*n) (b+11*q) :=
    ⟨hb,by omega,by unfold SccStore.tags; omega,hi.of_le (by omega),
      .inl (by unfold SccStore.tags; omega),by omega,le_rfl⟩
  have fwd : Space w q b b (b+11*q) (b+13*q) :=
    ⟨hb,le_rfl,by unfold SccStore.tags; omega,hi,.inr le_rfl,by omega,by omega⟩
  have low {l : ℕ} {M : Mem} (fr : WritesIn y.mem M b l) : GraphAt M key d i := by
    refine Block.HoldsList.frame hg fun z _ hz => fr z (.inl ?_)
    rw [Induce.length_pack] at hz
    omega
  obtain ⟨R,rows⟩ := ResidualRows.execute hd.verts hn hv hw hb (hi.of_le (by omega)) lim hg
  obtain ⟨u,g₀,f₀,eq₀⟩ := LinkRanks.rows s hq hw hi lim rows
  subst R
  have diag : Block.HoldsList i (vector key d.vs) u.mem :=
    (Block.holdsList_append_iff.mp (low rows.frame)).1
  obtain ⟨A,a⟩ := ResidualPass.reset hd.verts hn hq rows.words (by omega) hi diag
  obtain ⟨u₁,g₁,f₁,eq₁,_⟩ := LinkRanks.reset (s.frame f₀) hq hi a
  subst A
  have s₁ := s.frame (f₀.trans f₁)
  have revTable := rev.table hn rows.reverse (a.frame.keep (.inl le_rfl))
  have input : Block.HoldsList (i+2*n-2*n) (vector key d.vs) u₁.mem := by
    rw [Nat.add_sub_cancel]
    exact diag.frame fun z _ h => a.frame z (.inl (by rw [SccStore.length_vector] at h; omega))
  obtain ⟨B,x⟩ := SccPass.execute rev hn small hd.verts.length.symm a.words revTable rfl
    (by omega) input a.zero
  obtain ⟨g₂,s₂,f₂⟩ := LinkRanks.reverse s₁ hq hi
  obtain ⟨u₃,_,g₃,le₃,f₃,eq₃,ptr⟩ := LinkRanks.pass s₂ hv a.words rev rfl x
  subst B
  have saved : WritesIn u.mem u₃.mem (b+6*q) (b+11*q) :=
    (a.frame.widen le_rfl (by omega)).trans x.frame
  have live : Block.HoldsList i (vector key d.vs) u₃.mem :=
    diag.frame (fun z _ h => saved z (.inl (by rw [SccStore.length_vector] at h; omega)))
  obtain ⟨C,c⟩ := ResidualPass.reset hd.verts hn hq x.words (by omega) hi live
  have fr₃ := ((f₀.trans f₁).trans f₂).trans f₃
  obtain ⟨u₄,g₄,f₄,eq₄,keep⟩ := LinkRanks.reset (s.frame fr₃) hq hi c
  subst C
  have past := saved.trans (c.frame.widen le_rfl (by omega))
  have fwdTable := fwd.table hn rows.forward (past.keep (.inl le_rfl))
  have len := Pivot.roots_length hd
  have start : u₄.regs 8 = b+11*q-2*d.vs.length := by
    rw [keep,ptr]
    change b+11*q-2*(Pivot.roots d).length = _
    rw [len]
  have finished : Block.HoldsList (b+11*q-2*(Pivot.roots d).length)
      (vector key (Pivot.roots d)) u₃.mem := x.output
  rw [len] at finished
  have small' : d.vs.length ≤ q := by unfold Indexed.Data.vol at hv; omega
  have next := finished.frame (mem' := u₄.mem) (fun z lo _ => c.frame z (.inr (by omega)))
  obtain ⟨D,v⟩ := SccPass.execute fwd hn small hd.verts.length.symm c.words fwdTable len
    (by omega) next c.zero
  obtain ⟨g₅,s₅,f₅⟩ := LinkRanks.forward (s.frame (fr₃.trans f₄)) hq hi start
  obtain ⟨u₆,_,g₆,le₆,f₆,eq₆,_⟩ := LinkRanks.pass s₅ hv c.words fwd len v
  subst D
  have total : WritesIn y.mem u₆.mem b (b+13*q) :=
    ((rows.frame.widen le_rfl (by omega)).trans (past.widen (by omega) (by omega))).trans
      (v.frame.widen (by omega) le_rfl)
  have fr₆ := ((fr₃.trans f₄).trans f₅).trans f₆
  obtain ⟨z,g₇,f₇,me,flag⟩ := scan (s.frame fr₆) hd hn hv v.words hi lim (low total) (Pivot.ranks hd v.marks)
  have run := (g₀.seq (((((g₁.seq g₂).seq g₃).seq g₄).seq g₅).seq g₆)).seq g₇
  refine ⟨z,_,run,?_,me.symm ▸ v.words,me.symm ▸ total,fr₆.trans f₇,flag⟩
  unfold Pivot.charge SccReset.cost SccRows.cost ResidualRows.cost
  unfold n m at *
  omega

end DFVS.Flat.LinkSubgraph
