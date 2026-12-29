import GuessIsolate
import Pivot
import Copy
import RegionTest

/-! # Testing a deletion set by editing the current arc array -/
namespace DFVS.Flat.CheckCycle
open Cslib.WordRAM
open Slots (Words GraphAt Keep width stride BankAt)
open Induce (Mem arcs vertices)
open Indexed (Mask zero)

variable {V : Type} {q g : ℕ} {M N : Mem} {key : V → ℕ} {X : Mask V}
  {d : Indexed.Data V}

def offset (q : ℕ) (d : Indexed.Data V) := 8*q+2*d.vs.length

theorem size (key : V → ℕ) (d : Indexed.Data V) : (arcs key d).length = 2*d.es.length :=
  Induce.length_words _ _

theorem parts (h : GraphAt M key d (8*q)) :
    Block.HoldsList (offset q d) (arcs key d) M := by
  have a := (Block.holdsList_append_iff.mp h).2
  rw [Induce.length_vertices] at a
  exact a

theorem join (h : Block.HoldsList (8*q) (vertices key d) M)
    (a : Block.HoldsList (offset q d) (arcs key d) M) : GraphAt M key d (8*q) := by
  apply h.append
  rw [Induce.length_vertices]
  exact a

variable [Fintype V] [DecidableEq V]

theorem agrees (hd : d.Valid) (X : Mask V) :
    ((d.isolate X).val.pivot zero).val.isNone = (d.pivot X).val.isNone := by
  apply Bool.eq_iff_iff.mpr
  rw [Option.isNone_iff_eq_none,Option.isNone_iff_eq_none,((hd.isolate X).pivot zero).1,
    (hd.pivot X).1,Indexed.read_zero,Indexed.Data.isolate_rel,Compression.fvs_remove,
    Finset.union_empty]

def cost (d : Indexed.Data V) (X : Mask V) :=
  GuessIsolate.cost d + (12*d.es.length+2) + (12*(d.isolate X).val.es.length+2) +
    Pivot.charge (d.isolate X).val + (12*d.es.length+2) + 2

omit [Fintype V] in
theorem cost_le (d : Indexed.Data V) (X : Mask V) :
    cost d X ≤ 109*d.vs.length + 127*d.es.length + 23 := by
  have := GuessIsolate.size_le d X
  have h := Pivot.charge_detail (d.isolate X).val
  have eq : (d.isolate X).val.vs = d.vs := by rw [Indexed.Data.val_isolate]
  rw [eq] at h
  unfold cost GuessIsolate.cost
  omega

def word (key : V → ℕ) (d : Indexed.Data V) (X : Mask V) :=
  PivotScan.encode key ((d.isolate X).val.pivot zero).val

structure Tested (q g : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (X : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  low : Keep M N 0 (8*q)
  high : Keep M N (stride q) (42*(q*q))
  trace :
    let w := width q
    let i := offset q d
    ∃ A B C P, GuessIsolate.Built w q i (10*q) g M A key d X ∧
      Copy.Copied w A B i (12*q) (arcs key d) ∧
      Copy.Copied w B C (10*q) i (arcs key (d.isolate X).val) ∧
      Pivot.Computed q C P key (d.isolate X).val ∧
      Copy.Copied w P N (12*q) i (arcs key d)
  bounded : (RegionTest.entry N (word key d X)).data.Bounded (width q)
  halt : run (width q) RegionTest.program 2 (RegionTest.entry N (word key d X)) =
    some ((d.pivot X).val.isNone.toNat,2)

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (hx : BankAt M key X g) (lo : g+q ≤ 8*q) :
    ∃ N, Tested q g M N key d X := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have big := Pivot.low hq
  have hw : Fits (width q) (14*q) := (Pivot.room hq).of_le (by omega)
  have ho := hw.of_le (show 1 ≤ 14*q by omega)
  have len := size key d
  have len' := size key (d.isolate X).val
  have sub := GuessIsolate.size_le d X
  have hv' := (d.isolate_vol X).trans hv
  have hi : offset q d+2*d.es.length ≤ 10*q := by
    unfold offset
    unfold Indexed.Data.vol at hv
    omega
  have hb : offset q d = 8*q+2*d.vs.length := rfl
  obtain ⟨A,rem⟩ := GuessIsolate.execute hn hm (parts hg) hx (j := 10*q)
    hi (by omega) (by omega) (hw.of_le (by omega))
  obtain ⟨B,save⟩ := Copy.copy (j := 12*q) rem.original
    (.inl (by omega)) (hw.of_le (by omega)) (hw.of_le (by omega))
  have kept := rem.records.frame (mem' := B) (fun z _ r => save.written.away z (.inl (by omega)))
  obtain ⟨C,load⟩ := Copy.copy (j := offset q d) kept
    (.inr (by omega)) (hw.of_le (by omega)) (hw.of_le (by omega))
  have keepD : Keep M C 0 (offset q d) := by
    intro i _ r
    exact (load.written.away i (.inl r)).trans
      ((save.written.away i (.inl (by omega))).trans (rem.frame i (.inl (by omega))))
  have vc := hg.diagonal.frame (mem' := C) (fun z _ r =>
    keepD z (by omega) (by rw [Induce.length_vertices] at r; omega))
  have eq : (d.isolate X).val.vs = d.vs := by rw [Indexed.Data.val_isolate]
  have cg : GraphAt C key (d.isolate X).val (8*q) := by
    apply join
    · rw [vertices,eq]; exact vc
    · rw [offset,eq]; exact load.written.held
  have wc := load.fits (save.fits rem.words ho) ho
  obtain ⟨P,pivot⟩ := Pivot.execute (hd.isolate X) hn hv' wc cg
  have saved := save.written.held.frame (mem' := P) (fun z l r =>
    (pivot.frame z (.inl (by omega))).trans (load.written.away z (.inr (by omega))))
  obtain ⟨N,back⟩ := Copy.copy (j := offset q d) saved (.inr (by omega))
    (hw.of_le (by omega)) (hw.of_le (by omega))
  have wn := back.fits pivot.words ho
  have fr : Keep M N 0 (offset q d) := by
    intro z l r
    exact (back.written.away z (.inl r)).trans
      ((pivot.frame z (.inl (by omega))).trans (keepD z l r))
  have vn := hg.diagonal.frame (mem' := N) (fun z _ r =>
    fr z (by omega) (by rw [Induce.length_vertices] at r; omega))
  refine ⟨N,wn,join vn back.written.held,fr.sub le_rfl (by omega),?_,
    ⟨A,B,C,P,rem,save,load,pivot,back⟩,?_,?_⟩
  · intro i l r
    unfold stride at l
    rw [back.written.away _ (.inr (by omega)),pivot.frame _ (.inl (by unfold Pivot.base; omega)),
      load.written.away _ (.inr (by omega)),save.written.away _ (.inr (by omega)),
      rem.frame _ (.inr (by omega))]
  · have hl : word key d X ≤ q := by
      unfold word
      cases ((d.isolate X).val.pivot zero).val with
      | none => exact Nat.zero_le _
      | some v => exact hn.lt v
    refine ⟨?_,wn⟩
    intro r
    fin_cases r <;> apply hw.of_le <;> simp [RegionTest.entry] <;> omega
  · rw [← agrees hd X]
    exact RegionTest.decode _ _ _ _

end DFVS.Flat.CheckCycle
