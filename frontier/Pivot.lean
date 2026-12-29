import SccPass
import SccRows
import SccReset
import PivotScan

/-!
# Pivot detection in the shared graph memory

The graph is already packed. The five calls that construct the ranks
and the final arc scan use the same memory. The first pass reads the
original vertex records and leaves the roots for the next pass in its
output interval. Only the live tag cells are reset between passes.
-/
namespace DFVS.Flat.Pivot
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words WritesIn GraphAt width)
open SccBase (tables rank)
open SccStore (Space Table Tagged vector)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ}
  {q i b : ℕ} {M N : Mem}

def base (q : ℕ) := 43*(q*q)

theorem low (hq : 0 < q) : 14*q ≤ base q := by
  have : q ≤ q*q := Nat.le_mul_of_pos_left q hq
  unfold base
  omega

theorem room (hq : 0 < q) : Fits (width q) (base q+13*q) := by
  have h : q < 2^(q.log2+1) := (Nat.log2_lt hq.ne').mp (Nat.lt_succ_self _)
  have hh := Nat.mul_self_le_mul_self h.le
  have : q ≤ q*q := Nat.le_mul_of_pos_left q hq
  rw [Fits,width,show 2*q.log2+8 = (q.log2+1)+(q.log2+1)+6 by omega,pow_add,pow_add]
  unfold base
  omega

private theorem graph_frame (hg : GraphAt M key d (8*q)) (hv : d.vol ≤ q)
    (hq : 14*q ≤ b) (fr : WritesIn M N b i) : GraphAt N key d (8*q) := by
  refine Block.HoldsList.frame hg fun z _ hz => fr z (.inl ?_)
  rw [Induce.length_pack] at hz
  unfold Indexed.Data.vol at hv
  omega

private theorem reverseSpace (hv : d.vol ≤ q) :
    Space (width q) q (base q) (base q+q) (8*q+2*d.vs.length) (base q+11*q) := by
  unfold Indexed.Data.vol at hv
  have hq : 0 < q := by omega
  have := low hq
  exact ⟨by omega,by omega,by unfold SccStore.tags; omega,(room hq).of_le (by omega),
    .inl (by unfold SccStore.tags; omega),by omega,le_rfl⟩

private theorem forwardSpace (hq : 0 < q) :
    Space (width q) q (base q) (base q) (base q+11*q) (base q+13*q) := by
  have := low hq
  exact ⟨by omega,le_rfl,by unfold SccStore.tags; omega,room hq,.inr le_rfl,by omega,by omega⟩

variable [DecidableEq V]

/-- The first search reads the reversed graph. -/
def roots (d : Indexed.Data V) :=
  (RamScc.pass d.vs (tables d).rev d.vs.length d.es.length).work.out

private theorem second_input (hv : d.vol ≤ q) (hl : (roots d).length = d.vs.length)
    (hr : Block.HoldsList (b+11*q-2*(roots d).length) (vector key (roots d)) M)
    (h : WritesIn M N (b+6*q) (b+7*q)) :
    Block.HoldsList (b+11*q-2*d.vs.length) (vector key (roots d)) N := by
  rw [hl] at hr
  unfold Indexed.Data.vol at hv
  exact hr.frame (fun z lo _ => h z (.inr (by omega)))

variable [Fintype V]

theorem roots_length (hd : d.Valid) : (roots d).length = d.vs.length :=
  (RamScc.passes hd.verts.length (PivotScan.rows hd)).2.1

theorem ranks (hd : d.Valid) (h : Tagged key b q N
    (RamScc.pass (roots d) (tables d).fwd d.vs.length d.es.length).work) :
    ∀ v, N (b+6*q+key v) = rank d v+1 := by
  intro v
  have seen : v ∈ (RamScc.pass (roots d) (tables d).fwd d.vs.length d.es.length).work.seen := by
    have all := (RamScc.passes hd.verts.length (PivotScan.rows hd)).2.2.2.all
    exact all.symm ▸ Finset.mem_univ _
  exact (h v).trans (if_pos ((RamScc.mem_seen _ _).mp seen))

/-- Sum of instruction bounds. Every call includes its final halt. -/
def charge (d : Indexed.Data V) :=
  SccRows.cost d + SccReset.cost d + SccPass.cost d.vs.length d.es.length +
    SccReset.cost d + SccPass.cost d.vs.length d.es.length + PivotScan.cost d

omit [Fintype V] in
theorem charge_detail (d : Indexed.Data V) :
    charge d ≤ 277*d.vs.length + 159*d.es.length + 13 := by
  have h := PivotScan.cost_le d
  unfold charge SccRows.cost SccReset.cost SccPass.cost
  omega

omit [Fintype V] in
theorem charge_vol (d : Indexed.Data V) : charge d ≤ 420*d.vol := by
  have h := charge_detail d
  unfold Indexed.Data.vol
  omega

theorem charge_sharp (d : Indexed.Data V) :
    charge d ≤ 18*(d.pivot Indexed.zero).time := by
  have h := charge_detail d
  have k := PivotScan.lower_detail d
  omega

theorem charge_le (d : Indexed.Data V) : charge d ≤ 48*(d.pivot Indexed.zero).time := by
  have h := charge_sharp d
  omega

/-- The two searches read the tables built by the first call.
The second root interval is the first output interval. -/
structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) : Prop where
  frame : WritesIn M N (base q) (base q+13*q)
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  labels : ∀ v, N (base q+6*q+key v) = rank d v+1
  trace :
    let w := width q
    let b := base q
    let n := d.vs.length
    let m := d.es.length
    ∃ A B C D,
      SccRows.Built w q b M A key d ∧
      SccReset.Cleared w q b A B key d ∧
      SccPass.Done w q b (b+q) (8*q+2*n) (b+11*q) n m key (tables d).rev d.vs B C ∧
      SccReset.Cleared w q b C D key d ∧
      SccPass.Done w q b b (b+11*q) (b+13*q) n m key (tables d).fwd (roots d) D N ∧
      PivotScan.Scanned w N key d q (b+6*q)
  halt : run (width q) PivotScan.program (PivotScan.cost d)
    ⟨0,PivotScan.entry N d q (base q+6*q)⟩ =
      some (PivotScan.encode key (d.pivot Indexed.zero).val,PivotScan.cost d)

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) :
    ∃ N, Computed q M N key d := by
  let b := base q
  let n := d.vs.length
  let m := d.es.length
  have small : n+m+1 ≤ q := hv
  have hq : 0 < q := by omega
  have lo : 14*q ≤ b := low hq
  have hf : Fits (width q) (b+13*q) := room hq
  have ht : Fits (width q) (b+7*q) := hf.of_le (by omega)
  have hc : Fintype.card V = n := hd.verts.length.symm
  have R := reverseSpace hv
  have F := forwardSpace hq

  -- Build the two tables, preserving the original vertex and arc arrays.
  obtain ⟨A,rows⟩ := SccRows.execute hd hn hv hm (by omega : 0 < b)
    (hf.of_le (by omega)) lo hg
  have ga := graph_frame hg hv lo rows.frame
  obtain ⟨B,z₁⟩ := SccReset.execute hd hn hv rows.words ht lo ga
  have fB : WritesIn M B b (b+7*q) :=
    (rows.frame.widen le_rfl (by omega)).trans (z₁.frame.widen (by omega) le_rfl)
  have gb := graph_frame hg hv lo fB
  have rev : Table key (tables d).rev b q (b+q) B :=
    R.table hn rows.reverse (z₁.frame.keep (.inl le_rfl))
  have vs : Block.HoldsList (8*q+2*n-2*n) (vector key d.vs) B := by
    rw [Nat.add_sub_cancel]
    exact gb.diagonal

  -- Read the diagonal pairs in place. The first output survives the second reset.
  obtain ⟨C,first⟩ := SccPass.execute R hn small hc z₁.words rev rfl (by omega) vs z₁.zero
  have fC : WritesIn M C b (b+11*q) :=
    (fB.widen le_rfl (by omega)).trans (first.frame.widen (by omega) le_rfl)
  have gc := graph_frame hg hv lo fC
  obtain ⟨D,z₂⟩ := SccReset.execute hd hn hv first.words ht lo gc
  have fD : WritesIn M D b (b+11*q) :=
    fC.trans (z₂.frame.widen (by omega) (by omega))
  have kept : Slots.Keep A D b (b+6*q) :=
    (z₁.frame.keep (.inl le_rfl)).trans
      ((first.frame.keep (.inl le_rfl)).trans (z₂.frame.keep (.inl le_rfl)))
  have fwd : Table key (tables d).fwd b q b D := F.table hn rows.forward kept
  have inputs := second_input hv (roots_length hd) first.output z₂.frame

  -- The final labels are one-based because every vertex has been reached.
  obtain ⟨N,last⟩ := SccPass.execute F hn small hc z₂.words fwd (roots_length hd)
    (by omega) inputs z₂.zero
  have frame : WritesIn M N b (b+13*q) :=
    (fD.widen le_rfl (by omega)).trans (last.frame.widen (by omega) le_rfl)
  have gn := graph_frame hg hv lo frame
  have tag := ranks hd last.marks
  have scan := PivotScan.execute hd hn hv last.words
    (hf.of_le (show b+6*q+q ≤ b+13*q by omega)) (by omega) gn tag
  exact ⟨N,frame,last.words,gn,tag,⟨A,B,C,D,rows,z₁,first,z₂,last,scan⟩,scan.halt⟩

/-- Feeding an upper bound to the interpreter needs only the length
of the arc array. The last two equalities decode the two reply words
expected by the split routine. -/
theorem Computed.reply (h : Computed q M N key d) :
    let x := (d.pivot Indexed.zero).val
    ∃ z t, run (width q) PivotScan.program (11*d.es.length+2)
        ⟨0,PivotScan.entry N d q (base q+6*q)⟩ = some (z,t) ∧
      t = PivotScan.cost d ∧ (decide (0 < z)).toNat = x.isSome.toNat ∧
      z-1 = (x.map key).getD 0 := by
  intro x
  refine ⟨_,_,run_mono h.halt (PivotScan.cost_le d),rfl,?_⟩
  change (decide (0 < PivotScan.encode key x)).toNat = x.isSome.toNat ∧
    PivotScan.encode key x - 1 = (x.map key).getD 0
  cases x <;> simp [PivotScan.encode]

/-- The actual stop times, in order, for the same intermediate memories.
For the final scan the interpreter gets a bound independent of the answer. -/
theorem Computed.measured (h : Computed q M N key d) (hd : d.Valid) :
    let w := width q
    let b := base q
    let n := d.vs.length
    let m := d.es.length
    let r := SccRows.cost d
    let z := SccReset.cost d
    let p := SccPass.cost n m
    ∃ A B C D s t,
      SccRows.Built w q b M A key d ∧ SccReset.Cleared w q b A B key d ∧
      SccPass.Done w q b (b+q) (8*q+2*n) (b+11*q) n m key (tables d).rev d.vs B C ∧
      SccReset.Cleared w q b C D key d ∧
      SccPass.Done w q b b (b+11*q) (b+13*q) n m key (tables d).fwd (roots d) D N ∧
      run w SccRows.program r ⟨0,(SccRows.entry M d q b).data⟩ = some (1,r) ∧
      run w SccReset.program z (SccReset.entry A q b d) = some (0,z) ∧
      run w SccStep.program p (SccPass.entry q b (b+q) (8*q+2*n) (b+11*q) n m d.vs B) =
        some (b+11*q-2*n,s) ∧
      run w SccReset.program z (SccReset.entry C q b d) = some (0,z) ∧
      run w SccStep.program p (SccPass.entry q b b (b+11*q) (b+13*q) n m (roots d) D) =
        some (b+13*q-2*n,t) ∧
      run w PivotScan.program (11*m+2) ⟨0,PivotScan.entry N d q (b+6*q)⟩ =
        some (PivotScan.encode key (d.pivot Indexed.zero).val,PivotScan.cost d) ∧
      r+z+s+z+t+PivotScan.cost d ≤ charge d ∧ charge d ≤ 18*(d.pivot Indexed.zero).time := by
  intro w b n m r z p
  obtain ⟨A,B,C,D,rows,z₁,first,z₂,last,_⟩ := h.trace
  obtain ⟨s,hs,exit₁⟩ := first.halt
  obtain ⟨t,ht,exit₂⟩ := last.halt
  have len₂ : (RamScc.pass (roots d) (tables d).fwd n m).work.out.length = n := by
    have done := (RamScc.passes hd.verts.length (PivotScan.rows hd)).2.2.2
    exact done.forest.size.trans (by rw [done.all,Finset.card_univ]; exact hd.verts.length.symm)
  have addr₁ : SccPass.result d.vs (tables d).rev n m (b+11*q) = b+11*q-2*n := by
    change b+11*q-2*(roots d).length = _
    rw [roots_length hd]
  have addr₂ : SccPass.result (roots d) (tables d).fwd n m (b+13*q) = b+13*q-2*n := by
    rw [SccPass.result,len₂]
  rw [addr₁] at exit₁
  rw [addr₂] at exit₂
  refine ⟨A,B,C,D,s,t,rows,z₁,first,z₂,last,rows.halt,z₁.halt,exit₁,z₂.halt,exit₂,
    run_mono h.halt (PivotScan.cost_le d),?_,charge_sharp d⟩
  change r+z+s+z+t+PivotScan.cost d ≤ r+z+p+z+p+PivotScan.cost d
  change s ≤ p at hs
  change t ≤ p at ht
  omega

end DFVS.Flat.Pivot
