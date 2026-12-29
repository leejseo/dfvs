import Publish
import Pivot
import Copy

/-!
# Acyclicity of a returned region

Receive the mask bits on the parent keys, restrict the records to the
chosen vertices, and invoke the two-pass pivot computation. A private
copy restores the parent graph before the final two-instruction test.
-/
namespace DFVS.Flat.RegionTest
open Cslib.WordRAM
open Induce (Mem childKey pack result)
open Slots (width GraphAt Keep Words)
open Indexed (Code Mask zero read)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ}
  {q w : ℕ} {M N : Mem} {A : Mask V}

/-- Register 2 holds the pivot word. Zero means acyclic. -/
def program : Program .standard 3 :=
  [.branch (.eq 2 0) 2,.halt 0,.halt 1]

def entry (N : Mem) (x : ℕ) : State 3 := ⟨0,⟨![0,1,x],N⟩⟩

theorem fixed : program.length = 3 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]

theorem decode (w : ℕ) (N : Mem) (key : V → ℕ) (x : Option V) :
    run w program 2 (entry N (PivotScan.encode key x)) = some (x.isNone.toNat,2) := by
  cases x with
  | none =>
    have go : Next w program (entry N 0) ⟨2,(entry N 0).data⟩ := by
      unfold Next
      rw [step_branch (c := .eq 2 0) (t := 2) rfl,if_pos (by rfl)]
    exact (Executes.of_runs (.single go) (Executes.halt (step_halt (i := 1) rfl))).run_eq
  | some v =>
    let s := entry N (key v+1)
    have go : Next w program s ⟨1,s.data⟩ := by
      unfold Next
      rw [step_branch (c := .eq 2 0) (t := 2) rfl,if_neg
        (show ¬(Cond.eq 2 0).Holds s.data from Nat.succ_ne_zero _)]
      rfl
    exact (Executes.of_runs (.single go) (Executes.halt (step_halt (i := 0) rfl))).run_eq

variable [Fintype V] [DecidableEq V]

def word (key : V → ℕ) (d : Indexed.Data V) (A : Mask V) :=
  PivotScan.encode (childKey key A) ((d.induce A).val.pivot zero).val

theorem agrees (hd : d.Valid) (A : Mask V) :
    ((d.induce A).val.pivot zero).val.isNone = (d.acyclicRegion A).val := by
  apply Bool.eq_iff_iff.mpr
  rw [Option.isNone_iff_eq_none,((hd.induce A).pivot zero).1,hd.acyclicRegion,Indexed.read_zero,
    ← d.induce_graph A]
  rfl

theorem halt (hd : d.Valid) (A : Mask V) (w : ℕ) (N : Mem) (key : V → ℕ) :
    run w program 2 (entry N (word key d A)) = some ((d.acyclicRegion A).val.toNat,2) := by
  rw [← agrees hd]
  exact decode _ _ _ _

theorem word_le (hn : Keys.Names key q) (d : Indexed.Data V) (A : Mask V) :
    word key d A ≤ q := by
  unfold word
  cases ((d.induce A).val.pivot zero).val with
  | none => exact Nat.zero_le _
  | some v => exact hn.lt v.val

omit [DecidableEq V] in
theorem sizes (d : Indexed.Data V) (A : Mask V) :
    (d.induce A).val.vs.length ≤ d.vs.length ∧
    (d.induce A).val.es.length ≤ d.es.length := by
  simp only [Indexed.Data.induce,Code.val_bind,Code.val_pure,Code.val_keepMap]
  exact ⟨List.length_filterMap_le _ _,List.length_filterMap_le _ _⟩

def copyTime {U : Type} (g : Indexed.Data U) := 12*(g.vs.length+g.es.length)+2

def charge (d : Indexed.Data V) (A : Mask V) :=
  Publish.cost d + 16*d.vol + copyTime d + copyTime (d.induce A).val +
    Pivot.charge (d.induce A).val + copyTime d + 2

theorem charge_detail (d : Indexed.Data V) (A : Mask V) :
    charge d A ≤ 167*d.vs.length + 127*d.es.length + 39 := by
  obtain ⟨hv,he⟩ := sizes d A
  have hp := Pivot.charge_detail (d.induce A).val
  unfold charge Publish.cost copyTime Indexed.Data.vol
  omega

theorem lower (d : Indexed.Data V) (A : Mask V) :
    48*d.vs.length + 9*d.es.length + 43 ≤ (d.acyclicRegion A).time := by
  simp only [Indexed.Data.acyclicRegion,Indexed.Data.pivot,Indexed.Data.labels,
    Code.time_bind,Code.time_back,Indexed.Data.time_materialize,Code.time_pure,
    RamScc.program,RamScc.time_programFrom,Code.time_size,Code.val_size,
    Indexed.Data.nodes_length,Indexed.Data.wires_length]
  omega

theorem charge_le (_hd : d.Valid) (A : Mask V) :
    charge d A ≤ 30*(d.acyclicRegion A).time := by
  have := lower d A
  have := charge_detail d A
  omega

/-- The same memory is handed from one call to the next. The final
test reads the pivot word after the original graph has been restored. -/
structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (A : Mask V) : Prop where
  words : Words (width q) N
  keep : Keep M N (Slots.stride q) (42*(q*q))
  graph : GraphAt N key d (8*q)
  trace :
    let w := width q
    ∃ U B C D P, Publish.Written q M U key d A (5*q) ∧
      Induce.Produces w U B key d A (8*q) (10*q) (5*q) ∧
      Copy.Copied w B C (8*q) (12*q) (pack key d) ∧
      Copy.Copied w C D (10*q) (8*q) (result key d A) ∧
      Pivot.Computed q D P (childKey key A) (d.induce A).val ∧
      Copy.Copied w P N (12*q) (8*q) (pack key d)
  bounded : (entry N (word key d A)).data.Bounded (width q)
  halt : run (width q) program 2 (entry N (word key d A)) =
    some ((d.acyclicRegion A).val.toNat,2)

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (A : Mask V) :
    ∃ N, Computed q M N key d A := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw : Fits (width q) (14*q) :=
    (Slots.room hq (i:=0) (by omega)).of_le (Nat.le_add_right _ _)
  have hl : (pack key d).length ≤ 2*q := (Slots.length_le _ _).trans (by omega)
  have hs := Induce.result_le key d A
  let U := Slots.put M (5*q) q key d A
  have pub : Publish.Written q M U key d A (5*q) :=
    Publish.execute hm hd hn hv hg.diagonal (by omega) A
  have gu : GraphAt U key d (8*q) :=
    Block.HoldsList.frame hg (fun z l _ => pub.frame z (.inr (by omega)))
  have mask : Induce.Marks U key A (5*q) (8*q) := ⟨fun v => by have := hn.lt v; omega,pub.result⟩
  obtain ⟨B,restrict⟩ := Induce.produce (j:=10*q) d mask gu (by omega) (hw.of_le (by omega))
  have gb : GraphAt B key d (8*q) :=
    Block.HoldsList.frame gu (fun z _ u => restrict.written.away z (.inl (by omega)))
  have child : Keys.Names (childKey key A) q := ⟨Induce.injective hn.inj _,fun v => hn.lt v.val⟩
  have hb : Words (width q) B := Slots.pack_fits pub.words restrict.written
    (fun x hx => hw.of_le ((Slots.small child.lt (d.induce A).val x hx).le.trans (by omega)))

  -- Save the parent above the selected graph, then move the latter to the caller's slot.
  obtain ⟨C,save⟩ := Copy.copy (j:=12*q) (w:=width q) gb (.inl (by omega))
    (hw.of_le (by omega)) (hw.of_le (by omega))
  have gc : Block.HoldsList (10*q) (result key d A) C :=
    restrict.written.held.frame (fun z _ r => save.written.away z (.inl (by omega)))
  obtain ⟨D,load⟩ := Copy.copy (j:=8*q) gc (.inr (by omega))
    (hw.of_le (by omega)) (hw.of_le (by omega))
  have keptD : Block.HoldsList (12*q) (pack key d) D :=
    save.written.held.frame (fun z l _ => load.written.away z (.inr (by omega)))
  have one : Fits (width q) 1 := hw.of_le (by omega)
  have wd := load.fits (save.fits hb one) one
  have small : (d.induce A).val.vol ≤ q := by
    obtain ⟨a,b⟩ := sizes d A
    unfold Indexed.Data.vol at hv ⊢
    omega

  -- Only the separate work area of the component routine can change here.
  obtain ⟨P,pivot⟩ := Pivot.execute (hd.induce A) child small wd load.written.held
  have lo := Pivot.low hq
  have keptP : Block.HoldsList (12*q) (pack key d) P :=
    keptD.frame (fun z _ u => pivot.frame z (.inl (by omega)))
  obtain ⟨N,back⟩ := Copy.copy (j:=8*q) keptP (.inr (by omega))
    (hw.of_le (by omega)) (hw.of_le (by omega))
  have words := back.fits pivot.words one
  refine ⟨N,words,?_,back.written.held,⟨U,B,C,D,P,pub,restrict,save,load,pivot,back⟩,
    ?_,halt hd A _ _ _⟩
  · intro z l r
    unfold Slots.stride at l
    rw [back.written.away _ (.inr (by omega)),pivot.frame _ (.inl (by unfold Pivot.base; omega)),
      load.written.away _ (.inr (by omega)),save.written.away _ (.inr (by omega)),
      restrict.written.away _ (.inr (by omega)),pub.frame _ (.inr (by omega))]
  · refine ⟨?_,words⟩
    have h := word_le hn d A
    intro r
    fin_cases r <;> apply hw.of_le <;> simp [entry] <;> omega

/-- Interpreter results for the successive calls, with the mask port
charged by its trace and the search charged by its six-call bound. The
pivot is read before the restore and is the input of the final test. -/
theorem Computed.measured (h : Computed q M N key d A) (hd : d.Valid) :
    let w := width q
    let g := (d.induce A).val
    let L := (pack key d).length
    let R := (result key d A).length
    ∃ U B C D P s,
      Publish.Trace w (Publish.start M d q (5*q)) (d.vs.map A) U (Publish.cost d) ∧
      Induce.Produces w U B key d A (8*q) (10*q) (5*q) ∧
      Copy.Copied w B C (8*q) (12*q) (pack key d) ∧
      Copy.Copied w C D (10*q) (8*q) (result key d A) ∧
      Pivot.Computed q D P (childKey key A) g ∧
      Copy.Copied w P N (12*q) (8*q) (pack key d) ∧
      run w Induce.program (16*d.vol) ⟨0,(Induce.entry U d (8*q) (10*q) (5*q)).data⟩ =
        some (10*q+R,s) ∧
      run w Copy.program (6*L+2) ⟨0,(Copy.entry B (8*q) (12*q) L).data⟩ =
        some (12*q+L,6*L+2) ∧
      run w Copy.program (6*R+2) ⟨0,(Copy.entry C (10*q) (8*q) R).data⟩ =
        some (8*q+R,6*R+2) ∧
      run w PivotScan.program (11*g.es.length+2) ⟨0,PivotScan.entry P g q (Pivot.base q+6*q)⟩ =
        some (word key d A,PivotScan.cost g) ∧
      run w Copy.program (6*L+2) ⟨0,(Copy.entry P (12*q) (8*q) L).data⟩ =
        some (8*q+L,6*L+2) ∧
      run w program 2 (entry N (word key d A)) = some ((d.acyclicRegion A).val.toNat,2) ∧
      Publish.cost d+s+(6*L+2)+(6*R+2)+Pivot.charge g+(6*L+2)+2 ≤ charge d A ∧
      charge d A ≤ 30*(d.acyclicRegion A).time := by
  intro w g L R
  obtain ⟨U,B,C,D,P,pub,restrict,save,load,pivot,back⟩ := h.trace
  obtain ⟨s,hs,stop⟩ := restrict.halt
  refine ⟨U,B,C,D,P,s,pub.trace,restrict,save,load,pivot,back,stop,save.halt,load.halt,
    run_mono pivot.halt (PivotScan.cost_le g),back.halt,h.halt,?_,charge_le hd A⟩
  dsimp only [g,L,R,charge,copyTime,result]
  rw [Induce.length_pack,Induce.length_pack]
  omega

end DFVS.Flat.RegionTest
