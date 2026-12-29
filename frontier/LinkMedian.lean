import LinkEvents
import LinkQuery

/-! # Conditional linked median from the two parent banks -/
namespace DFVS.Flat.LinkMedian
open Cslib.WordRAM Cut.Net
open Link (Arg Layout Segment)
open Slots (Words width BankAt Keep)
open Pivot (base)
open NetMedian (count)
open LinkBanks (Loc StateAt)
open LinkFlow (Keeps)
open Induce (Mem)
open Indexed (Mask single)
open RootQuery (network flow)

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
  {q k j : ℕ} {key : V → ℕ} {x y z : Data 48} {N : Mem}
  {v : V} {S B : Mask V} {a : d.Tables}

def median := (LinkResidual.ranks.seq LinkEvents.events).seq (Segment.assignments [.const 25 1])

def finish := LinkGuard.onSuccess median

theorem good : finish.Good :=
  LinkGuard.good ((LinkResidual.good.seq LinkEvents.good).seq (Segment.assignments_good _))

structure Saved (y z : Data 48) (q : ℕ) : Prop where
  keep : Keep y.mem z.mem (3*q) (base q)
  high : ∀ i, base q+180*q ≤ i → z.mem i = y.mem i

set_option maxHeartbeats 850000 in
theorem simulate (u : Loc y d q k j) (p : LinkBack.Reversed y d q)
    (hd : d.Valid) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (h : NetMedian.Computed q y.mem N key d (network d v B k) a.1 a.2.1 a.2.2) :
    ∃ z t, median.RunsTo (width q) y z t ∧ t ≤ 201+2*NetMedian.charge d ∧
      z.mem = N ∧ Keeps y z ∧ z.regs 25 = 1 ∧ Saved y z q := by
  obtain ⟨H,A,C,D,hr,ev,cl,fi,sc,pa⟩ := h.trace
  obtain ⟨u₁,_,go₁,le₁,eq₁,fr₁⟩ := LinkResidual.execute u p hd hv hm hr
  subst H
  obtain ⟨u₂,go₂,eq₂,fr₂⟩ := LinkEvents.read (LinkForward.same u fr₁) hv ev
  subst A
  have t₂ := fr₁.trans fr₂
  obtain ⟨u₃,go₃,eq₃,fr₃⟩ := LinkEvents.clear (LinkForward.same u t₂) hv ev.words cl
  subst C
  have t₃ := t₂.trans fr₃
  obtain ⟨u₄,_,go₄,le₄,eq₄,fr₄⟩ := LinkEvents.fill (LinkForward.same u t₃) hv fi
  subst D
  have t₄ := t₃.trans fr₄
  obtain ⟨u₅,_,go₅,le₅,eq₅,fr₅,th⟩ := LinkEvents.scan (LinkForward.same u t₄) hv sc
  have t₅ := t₄.trans fr₅
  rw [← eq₅] at pa
  obtain ⟨u₆,go₆,eq₆,fr₆⟩ := LinkEvents.pair (LinkForward.same u t₅) hv th pa
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have set := LinkGuard.set 25 1 ((Pivot.room hq).of_le (by omega)) u₆
  have run := (go₁.seq ((((go₂.seq go₃).seq go₄).seq go₅).seq go₆)).seq set
  refine ⟨_,_,run,?_,eq₆,(t₅.trans fr₆).trans (LinkTables.keep _ (by decide)),by simp,?_⟩
  · unfold NetMedian.charge
    omega
  have top : count d+1 ≤ 3*q := by unfold count; unfold Indexed.Data.vol at hv; omega
  have lo := Pivot.low hq
  constructor
  · intro i l b
    change u₆.mem i = _
    rw [eq₆,pa.frame i (.inr (by omega)),eq₅,fi.frame i (.inl b),cl.frame i (.inl b),
      ev.frame i (.inr l),hr.frame i (.inl (by omega))]
  · intro i l
    change u₆.mem i = _
    rw [eq₆,pa.frame i (.inr (by omega)),eq₅,fi.frame i (.inr (by omega)),
      cl.frame i (.inr (by omega)),ev.frame i (.inr (by omega)),hr.frame i (.inr (by omega))]

structure Result (x z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (v : V) (S B : Mask V) : Prop where
  out : StateAt z d key q k j
  flag : z.regs 25 = (d.rootPair v B k).val.isSome.toNat
  keep : Keep x.mem z.mem (8*q) (base q)
  high : ∀ i, base q+180*q ≤ i → z.mem i = x.mem i
  block : BankAt z.mem key B (6*q)
  sep : BankAt z.mem key S (7*q)
  pivot : BankAt z.mem key (single v) (3*q)
  read : (if z.regs 25 = 0 then none else some (RootQuery.output z.mem key q)) =
    (d.rootPair v B k).val
  pair : ∀ R Y, (d.rootPair v B k).val = some (R,Y) →
    BankAt z.mem key R 0 ∧ BankAt z.mem key Y q

theorem execute (h : LinkQuery.Reached x y d key q k j v S B)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) :
    ∃ z t, finish.RunsTo (width q) y z t ∧ t ≤ 40*(d.rootPair v B k).time ∧
      Result x z d key q k j v S B := by
  have fr : Keeps y (y.set 0 0) := LinkTables.keep y (by decide)
  have u := LinkForward.same h.out.toLoc fr
  have eq := RootQuery.value hd v B k
  have flag := h.flag
  cases e : (flow d v B k).val with
  | none =>
    rw [e,Option.map_none] at eq
    rw [eq] at flag
    refine ⟨_,_,LinkGuard.skip median flag,?_,⟨u,h.out.words,h.out.graph⟩,h.flag,h.keep,h.high,
      h.block,h.sep,h.pivot,?_,?_⟩
    · rw [RootQuery.time_eq hd,RootQuery.amount]
      omega
    · rw [eq,if_pos (show (y.set 0 0).regs 25 = 0 from flag)]
    · simp [eq]
  | some a =>
    rw [e,Option.map_some] at eq
    rw [eq] at flag
    have yes : y.regs 25 ≠ 0 := by rw [flag]; exact Nat.one_ne_zero
    obtain ⟨p,payload⟩ := h.payload a e
    obtain ⟨N,m⟩ := NetMedian.execute (g := network d v B k) hd hn hv h.out.words h.out.graph
      h.nodes h.wires payload.flow payload.src payload.dst
    obtain ⟨z,t,run,le,mem,keep,ok,sv⟩ := simulate (v := v) (B := B) (a := a)
      u (LinkFlow.Regs.frame p fr) hd hv h.out.words m
    subst N
    have low := Pivot.low (lt_of_lt_of_le (Nat.succ_pos _) hv)
    refine ⟨_,_,LinkGuard.enter yes run,?_,⟨LinkForward.same u keep,m.words,m.graph⟩,
      by rw [eq]; exact ok,?_,?_,?_,?_,?_,?_,?_⟩
    · have l : NetMedian.charge d ≤ 16*((RootQuery.labels d v B k a).time+
          (RootQuery.median d v B k a).time) :=
        NetMedian.charge_sharp d (network d v B k) a.1 a.2.1 a.2.2
      rw [RootQuery.time_eq hd,RootQuery.amount,e]
      simp only
      omega
    · intro i l b
      exact (sv.keep i (by omega) b).trans (h.keep i l b)
    · exact fun i l => (sv.high i l).trans (h.high i l)
    · exact h.block.frame hn.lt (fun i l b => sv.keep i (by omega) (by omega))
    · exact h.sep.frame hn.lt (fun i l b => sv.keep i (by omega) (by omega))
    · exact h.pivot.frame hn.lt (fun i l b => sv.keep i (by omega) (by omega))
    · rw [ok,if_neg (by decide : (1 : ℕ) ≠ 0),RootQuery.output_eq m.left m.right]
      exact eq.symm
    · intro R Y hp
      rw [eq,Option.some.injEq] at hp
      have hl : (RootQuery.median d v B k a).val.1 = R := congrArg Prod.fst hp
      have hr : (RootQuery.median d v B k a).val.2 = Y := congrArg Prod.snd hp
      rw [← hl,← hr]
      exact ⟨m.left,m.right⟩

end DFVS.Flat.LinkMedian
