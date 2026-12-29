import LinkRounds

/-!
# A linked implementation of the entire indexed split

This segment never halts. Each branch returns to the same next
instruction. Register 41 gives the success bit and register 40 the
child budget, with the masks in the canonical parent layout.
-/
namespace DFVS.Flat.LinkSeparator
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (BankAt width Keep Words GraphAt)
open Pivot (base)
open LinkBanks (StateAt Loc)
open Indexed (Mask zero Division single diff one)
open LinkIf (branch)

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
  {key : V → ℕ} {v : V} {q k j : ℕ} {x y z : Data 48}

def positive := (((LinkQuery.first.seq LinkMedian.finish).seq LinkAdvance.loop).seq
  (Segment.assignments [.const 41 1]))

def none := Segment.assignments ([.const 40 0,.const 41 0] : List (Arg 48))
def empty := Segment.assignments ([.copy 40 26,.const 41 1] : List (Arg 48))

def route := branch 14 0 none (branch 14 1 empty positive)
def tail := (Segment.assignments LinkBanks.args).seq route
def separator := LinkSplit.beginSplit.seq tail

theorem positive_good : positive.Good :=
  ((LinkQuery.first_good.seq LinkMedian.good).seq LinkAdvance.good).seq
    (Segment.assignments_good _)

theorem good : separator.Good :=
  LinkSplit.good.seq ((Segment.assignments_good _).seq (LinkIf.good _ _
    (Segment.assignments_good _) (LinkIf.good _ _ (Segment.assignments_good _) positive_good)))

structure Result (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k : ℕ) (o : Option (Division V)) : Prop where
  out : ∃ j, StateAt z d key q k j
  keep : Keep y.mem z.mem (12*q) (base q)
  high : ∀ i, base q+180*q ≤ i → z.mem i = y.mem i
  flag : z.regs 41 = o.isSome.toNat
  budget : z.regs 40 = (o.map Division.budget).getD 0
  ready : ∀ p, o = some p → Store.Parent z.mem q key d p

omit [Fintype V] [DecidableEq V] in
theorem Result.before {o : Option (Division V)} (r : Result y z d key q k o)
    (lo : Keep x.mem y.mem (12*q) (base q))
    (hi : ∀ i, base q+180*q ≤ i → y.mem i = x.mem i) : Result x z d key q k o :=
  ⟨r.out,lo.trans r.keep,fun i u => (r.high i u).trans (hi i u),r.flag,r.budget,r.ready⟩

theorem positive_run (s : StateAt y d key q k (k+1)) (hd : d.Valid)
    (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (ready : Store.Parent y.mem q key d (SplitStart.masks k v)) :
    let r := d.rounds v k (k+1) (single v) (diff one (single v))
    ∃ z t, positive.RunsTo (width q) y z t ∧ t ≤ 200*r.time+1 ∧
      Result y z d key q k (some r.val) := by
  intro r
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  obtain ⟨u,g₁,b⟩ := LinkBanks.execute s hd hn hv (S := single v)
    (B := diff one (single v)) ready.a.read ready.b.read ready.s.read
  obtain ⟨a,_,g₂,l₂,f⟩ := LinkQuery.run _ g₁ le_rfl hd hn hv hk b
  obtain ⟨m,_,g₃,l₃,h⟩ := LinkMedian.execute f hd hn hv
  obtain ⟨c,_,g₄,l₄,o⟩ := LinkAdvance.execute hd hn hv hk le_rfl (LinkAdvance.current h)
  have g₅ := LinkGuard.set 41 1 ((Pivot.room hq).of_le (by omega)) c
  have run := ((g₂.seq g₃).seq g₄).seq g₅
  obtain ⟨j,out⟩ := o.out
  let z := c.set 41 1
  have done : StateAt z d key q k j :=
    ⟨⟨out.budget,out.volume,out.diag,out.size,out.endpos,out.arcpos,out.exponent,
      out.ctrl,out.base,out.wire,out.rounds⟩,out.words,out.graph⟩
  refine ⟨z,_,run,?_,⟨j,done⟩,(h.keep.sub (by omega) le_rfl).trans o.keep,
    fun i l => (o.high i l).trans (h.high i l),rfl,o.budget,?_⟩
  · unfold r
    omega
  intro p hp
  cases hp
  exact ⟨⟨fun u => by have := hn.lt u; omega,o.left⟩,
    ⟨fun u => by have := hn.lt u; omega,o.right⟩,
    ⟨fun u => by have := hn.lt u; omega,o.sep⟩,done.graph⟩

theorem route_run (s : StateAt y d key q k (SplitStart.status k (d.pivot zero).val))
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (flag : y.regs 14 = SplitStart.status k (d.pivot zero).val)
    (h : SplitStart.Ready y.mem q key d k (d.pivot zero).val) :
    ∃ z t, route.RunsTo (width q) y z t ∧ t ≤ 200*SplitPivot.rounds d k+8 ∧
      Result y z d key q k (d.split k).val := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have h1 : Fits (width q) 1 := (Pivot.room hq).of_le (by omega)
  rw [← SplitStart.agreement hd,SplitStart.answer,SplitPivot.rounds]
  cases e : (d.pivot zero).val with
  | none =>
    rw [e,SplitStart.status] at flag s
    rw [e,SplitStart.Ready] at h
    let u := (y.set 0 0).set 0 1
    have go : empty.RunsTo (width q) u ((u.set 40 (u.regs 26)).set 41 1) 2 :=
      Segment.assign (args := [.copy 40 26,.const 41 1]) (by simp [Arg.Safe,Arg.safe,Arg.value,h1])
    have run := LinkIf.no (by decide : (14 : Fin 48) ≠ 0) (fits_zero _)
      (show y.regs 14 ≠ 0 by omega) none
      (LinkIf.yes (by decide : (14 : Fin 48) ≠ 0) h1
        (show (y.set 0 0).regs 14 = 1 from flag) positive go)
    refine ⟨_,_,run,by simp,⟨1,⟨s.budget,s.volume,s.diag,s.size,s.endpos,s.arcpos,
      s.exponent,s.ctrl,s.base,s.wire,s.rounds⟩,s.words,s.graph⟩,fun _ _ _ => rfl,
      fun _ _ => rfl,rfl,s.budget,?_⟩
    intro p hp
    cases hp
    exact h
  | some v =>
    rw [e,SplitStart.status] at flag s
    rw [e,SplitStart.Ready] at h
    by_cases kz : k = 0
    · rw [if_pos kz] at flag s h
      simp only [if_pos kz]
      let u := y.set 0 0
      have go : none.RunsTo (width q) u ((u.set 40 0).set 41 0) 2 :=
        Segment.assign (args := [.const 40 0,.const 41 0]) (by simp [Arg.Safe,Arg.safe,Arg.value])
      have run := LinkIf.yes (by decide : (14 : Fin 48) ≠ 0) (fits_zero _) flag
        (branch 14 1 empty positive) go
      exact ⟨_,_,run,by simp,⟨0,⟨s.budget,s.volume,s.diag,s.size,s.endpos,s.arcpos,s.exponent,
        s.ctrl,s.base,s.wire,s.rounds⟩,s.words,s.graph⟩,fun _ _ _ => rfl,fun _ _ => rfl,
        rfl,rfl,by simp⟩
    rw [if_neg kz] at flag s h
    simp only [if_neg kz]
    obtain ⟨z,t,go,le,out⟩ := positive_run (LinkExit.set0 (LinkExit.set0 s 0) 1) hd hn hv hk h
    have run := LinkIf.no (by decide : (14 : Fin 48) ≠ 0) (fits_zero _)
      (show y.regs 14 ≠ 0 by omega) none
      (LinkIf.no (by decide : (14 : Fin 48) ≠ 0) h1
        (show (y.set 0 0).regs 14 ≠ 1 from (show y.regs 14 ≠ 1 by omega)) empty go)
    exact ⟨z,_,run,by omega,out.before (fun _ _ _ => rfl) (fun _ _ => rfl)⟩

theorem tail_run (h : LinkSplit.Result x y d key q k) (hd : d.Valid)
    (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q) :
    ∃ z t, tail.RunsTo (width q) y z t ∧ t ≤ 200*SplitPivot.rounds d k+23 ∧
      Result x z d key q k (d.split k).val := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  obtain ⟨start,loc⟩ := LinkBanks.init h.regs h.flag hq
  obtain ⟨z,t,go,le,out⟩ := route_run ⟨loc,h.words,h.graph⟩ hd hn hv hk h.flag h.ready
  exact ⟨z,_,start.seq go,by omega,out.before (h.keep.sub (by omega) le_rfl)
    (fun i l => h.high i (by omega))⟩

theorem execute (s : LinkPivot.Params y d q k) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hk : k ≤ q) (hw : Words (width q) y.mem)
    (hg : GraphAt y.mem key d (8*q)) :
    ∃ z t, separator.RunsTo (width q) y z t ∧ t ≤ 240*(d.split k).time ∧
      Result y z d key q k (d.split k).val := by
  obtain ⟨a,_,go,le,h⟩ := LinkSplit.execute s hd hn hv hk hw hg
  obtain ⟨z,_,run,time,out⟩ := tail_run h hd hn hv hk
  refine ⟨z,_,go.seq run,?_,out⟩
  have start := LinkSplit.cost_le hd k
  have l := PivotScan.lower_detail d
  rw [SplitStart.indexed_time hd k,
    show SplitStart.residual d k = (d.pivot zero).time+SplitPivot.rounds d k from rfl] at start ⊢
  omega

end DFVS.Flat.LinkSeparator
