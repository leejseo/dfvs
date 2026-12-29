import LinkFilter

/-! # A region acyclicity bit on the linked program

This segment reads the high mask bank, leaves the parent records intact
and writes its result to one of registers 36 through 39. Earlier bits
survive subsequent tests.
-/
namespace DFVS.Flat.LinkAcyclic
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (Words GraphAt BankAt width Keep)
open Pivot (base)
open LinkBanks (StateAt Loc)
open LinkFlow (Keeps)
open Indexed (Mask zero)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {A : Mask V}
  {q k j m : ℕ} {r : Fin 48} {y z : Data 48}

def decodeArgs : List (Arg 48) := [.const 0 0,.const 1 1,.copy 2 9,.const 3 0]

def decode (r : Fin 48) :=
  Link.call (Layout.low (by decide : 3+2 ≤ 48)) decodeArgs RegionTest.program 0 r

def test (m : ℕ) (r : Fin 48) :=
  (((LinkFilter.copy m 5).seq LinkFilter.filter).seq LinkSubgraph.test).seq (decode r)

theorem good (m : ℕ) (r : Fin 48) : (test m r).Good :=
  (((LinkFilter.copy_good m 5).seq LinkFilter.good).seq LinkSubgraph.good).seq
    (Link.call_good _ _ RegionTest.fixed.2 _ _)

def Other (r : Fin 48) (y z : Data 48) :=
  ∀ i : Fin 48, 26 ≤ i.val → i ≠ r → z.regs i = y.regs i

theorem Other.loc (h : Other r y z) (s : Loc y d q k j) (lo : 36 ≤ r.val) (hi : r.val ≤ 39) :
    Loc z d q k j :=
  ⟨(h 26 (by decide) (by omega)).trans s.budget,(h 27 (by decide) (by omega)).trans s.volume,
    (h 28 (by decide) (by omega)).trans s.diag,(h 29 (by decide) (by omega)).trans s.size,
    (h 30 (by decide) (by omega)).trans s.endpos,(h 31 (by decide) (by omega)).trans s.arcpos,
    (h 32 (by decide) (by omega)).trans s.exponent,(h 33 (by decide) (by omega)).trans s.ctrl,
    (h 34 (by decide) (by omega)).trans s.base,(h 35 (by decide) (by omega)).trans s.wire,
    (h 47 (by decide) (by omega)).trans s.rounds⟩

theorem bit (r : Fin 48) (v : Option V) (hn : Keys.Names key q) (hq : 0 < q)
    (hw : Words (width q) y.mem) (h : y.regs 9 = PivotScan.encode key v) :
    ∃ z, (decode r).RunsTo (width q) y z 10 ∧ z.mem = y.mem ∧
      Other r y z ∧ z.regs r = v.isNone.toNat := by
  have hi := Pivot.room hq
  have ok : Arg.Safe (width q) y decodeArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,decodeArgs]
    exact hi.of_le (by omega)
  let x := (RegionTest.entry y.mem (PivotScan.encode key v)).data
  have hx : x.Bounded (width q) := by
    refine ⟨?_,hw⟩
    intro u
    have le : PivotScan.encode key v ≤ q := by
      cases v with
      | none => exact Nat.zero_le _
      | some a => exact hn.lt a
    fin_cases u <;> apply hi.of_le <;> simp [x,RegionTest.entry] <;> omega
  have reg (u : Fin 3) :
      (Arg.eval y decodeArgs).regs ((Layout.low (by decide : 3+2 ≤ 48)).reg u) = x.regs u := by
    fin_cases u <;> first | rfl | exact h
  have run : ∃ pc, Runs (width q) RegionTest.program ⟨0,x⟩ ⟨pc,x⟩ 1 ∧
      step (width q) RegionTest.program ⟨pc,x⟩ = .halt v.isNone.toNat := by
    cases v with
    | none =>
      refine ⟨2,.single ?_,step_halt (s := ⟨2,x⟩) (i := 1) rfl⟩
      unfold Next
      rw [step_branch (c := .eq 2 0) (t := 2) rfl,if_pos (by rfl)]
    | some u =>
      refine ⟨1,.single ?_,step_halt (s := ⟨1,x⟩) (i := 0) rfl⟩
      unfold Next
      rw [step_branch (c := .eq 2 0) (t := 2) rfl,if_neg
        (show ¬(Cond.eq 2 0).Holds x from Nat.succ_ne_zero _)]
  obtain ⟨pc,go,stop⟩ := run
  obtain ⟨z,run,val,mem,fr⟩ := Link.native (limit := 26) (by decide : 3+2 ≤ 48) (by decide)
    (by simp [decodeArgs,Arg.dest]) RegionTest.fixed.2.2 ok hx reg rfl rfl go stop r
  exact ⟨z,run,mem,fr,val⟩

structure Frame (q : ℕ) (y z : Data 48) : Prop where
  low : ∀ i, i < 5*q → z.mem i = y.mem i
  middle : Keep y.mem z.mem (6*q) (10*q)
  stack : Keep y.mem z.mem (12*q) (base q)
  high : ∀ i, base q+13*q ≤ i → z.mem i = y.mem i

theorem Frame.trans {u : Data 48} (p : Frame q y z) (s : Frame q z u) : Frame q y u :=
  ⟨fun i h => (s.low i h).trans (p.low i h),
    fun i l b => (s.middle i l b).trans (p.middle i l b),
    fun i l b => (s.stack i l b).trans (p.stack i l b),
    fun i h => (s.high i h).trans (p.high i h)⟩

theorem Frame.bank (p : Frame q y z) (a : BankAt y.mem key A (base q+m*q)) (hm : 13 ≤ m) :
    BankAt z.mem key A (base q+m*q) := by
  intro v
  rw [p.high _ (by have := Nat.mul_le_mul_right q hm; omega)]
  exact a v

variable [Fintype V] [DecidableEq V]

structure Checked (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (r : Fin 48) (A : Mask V) : Prop where
  out : StateAt z d key q k j
  frame : Frame q y z
  other : Other r y z
  flag : z.regs r = (d.acyclicRegion A).val.toNat

set_option maxHeartbeats 800000 in
theorem execute (s : StateAt y d key q k j) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (r : Fin 48) (lo : 36 ≤ r.val) (hi : r.val ≤ 39) (hm : m < 180)
    (a : BankAt y.mem key A (base q+m*q)) :
    ∃ z t, (test m r).RunsTo (width q) y z t ∧ t ≤ 24*(d.acyclicRegion A).time ∧
      Checked y z d key q k j r A := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have low := Pivot.low hq
  obtain ⟨u,go₁,hu,fr₁,f₁,ha⟩ := LinkFilter.transfer s hd hn hv hm (by decide : 5 < 8) a
  obtain ⟨v,_,go₂,le₂,child⟩ := LinkFilter.execute hu hn hv ha
  let h := (d.induce A).val
  have names : Keys.Names (Induce.childKey key A) q :=
    ⟨Induce.injective hn.inj _,fun v => hn.lt v.val⟩
  obtain ⟨n,m⟩ := RegionTest.sizes d A
  have vol : h.vol ≤ q := by unfold h Indexed.Data.vol; unfold Indexed.Data.vol at hv; omega
  obtain ⟨b,_,go₃,le₃,sub⟩ := LinkSubgraph.execute child.regs (hd.induce A) names vol child.words
    (by omega) (Pivot.room hq) (by unfold Indexed.Data.vol at hv; omega) child.graph
  obtain ⟨z,go₄,me,other,val⟩ := bit r _ names hq sub.words sub.pivot
  rw [RegionTest.agrees hd] at val
  have before := (fr₁.trans child.same).trans sub.same.high
  have high : Other r y z := fun i t e => (other i t e).trans (before i t)
  have fr : Frame q y z := by
    constructor
    · intro i l
      rw [me,sub.frame i (.inl (by omega)),child.frame i (.inl (by omega)),f₁ i (.inl l)]
    · intro i l t
      rw [me,sub.frame i (.inl (by omega)),child.frame i (.inl t),f₁ i (.inr (by omega))]
    · intro i l t
      rw [me,sub.frame i (.inl t),child.frame i (.inr l),f₁ i (.inr (by omega))]
    · intro i l
      rw [me,sub.frame i (.inr l),child.frame i (.inr (by omega)),f₁ i (.inr (by omega))]
  refine ⟨_,_,((go₁.seq go₂).seq go₃).seq go₄,?_,⟨high.loc s.toLoc lo hi,
    me.symm ▸ sub.words,?_⟩,fr,high,val⟩
  · have := RegionTest.lower d A
    have := Pivot.charge_detail (d.induce A).val
    unfold LinkFilter.copyTime
    unfold Indexed.Data.vol at le₂
    omega
  have len := Slots.length_le key d
  exact Block.HoldsList.frame s.graph (fun i l h => fr.middle i (by omega) (by omega))

end DFVS.Flat.LinkAcyclic
