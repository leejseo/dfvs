import LinkSideExit
import LinkRoundMedian

/-! # Separator loop over a resident pivot, counter and two mask banks

The loop starts immediately after a root query. Register 47 counts
remaining rounds including the current one. The continuation bit in
register 42 is written only after all uses of the network registers.
-/
namespace DFVS.Flat.LinkAdvance
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (BankAt width Keep)
open Pivot (base)
open LinkBanks (StateAt Loc)
open Indexed (Mask zero Division single)
open LinkIf (branch)

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
  {key : V → ℕ} {B S R Y : Mask V} {v : V}
  {q k j t : ℕ} {x y z : Data 48} {p : Division V}

def repeatCall := ((LinkPlace.send 0 22).seq LinkRoundMedian.retry).seq
  (Segment.assignments [.const 42 1])

def subArgs : List (Arg 48) := [.const 0 1,.bin .sub 47 47 0]

def reduce :=
  (Segment.assignments subArgs).seq (branch 47 0 LinkExit.exhausted repeatCall)

def handle := branch 25 0 reduce LinkExit.select

def advance := branch 25 0 LinkExit.failed (LinkDivision.evaluate.seq handle)

def loop := LinkIf.loop advance

theorem good : loop.Good := by
  have a : repeatCall.Good :=
    ((LinkPlace.good _ _).seq LinkRoundMedian.retry_good).seq (Segment.assignments_good _)
  have b : reduce.Good :=
    (Segment.assignments_good _).seq (LinkIf.good _ _ LinkExit.exhausted_good a)
  have c : handle.Good := LinkIf.good _ _ b LinkExit.good
  exact LinkIf.loop_good (LinkIf.good _ _ LinkExit.failed_good (LinkDivision.good.seq c))

structure Current (y : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (v : V) (S B : Mask V) : Prop where
  out : StateAt y d key q k j
  flag : y.regs 25 = (d.rootPair v B k).val.isSome.toNat
  block : BankAt y.mem key B (6*q)
  sep : BankAt y.mem key S (7*q)
  pivot : BankAt y.mem key (single v) (3*q)
  pair : ∀ R Y, (d.rootPair v B k).val = some (R,Y) →
    BankAt y.mem key R 0 ∧ BankAt y.mem key Y q

theorem current (h : LinkMedian.Result x y d key q k j v S B) :
    Current y d key q k j v S B :=
  ⟨h.out,h.flag,h.block,h.sep,h.pivot,h.pair⟩

structure NextRound (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (v : V) (S B : Mask V) : Prop where
  state : Current (z.set 0 0) d key q k j v S B
  keep : Keep y.mem z.mem (12*q) (base q)
  high : ∀ i, base q+180*q ≤ i → z.mem i = y.mem i
  again : z.regs 42 = 1

theorem retry (s : StateAt y d key q k j)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (hs : BankAt y.mem key S (base q+16*q)) (hb : BankAt y.mem key B (base q+22*q))
    (hp : BankAt y.mem key (single v) (3*q)) :
    ∃ z u, repeatCall.RunsTo (width q) y z u ∧
      u ≤ 78*d.vs.length+101+100*(d.rootPair v B k).time ∧ NextRound y z d key q k j v S B := by
  obtain ⟨a,t₁,g₁,l₁,p⟩ := LinkPlace.execute s hd hn hv (by decide : 0 ≤ 22)
    (by decide : 22 ≤ 22) hs (A := zero) (B := B) (by rfl) hb
  have pivot := hp.frame hn.lt (p.keep.sub le_rfl (by omega))
  obtain ⟨b,t₂,g₂,l₂,r⟩ := LinkRoundMedian.repeat_query p.out hd hn hv hk p.left p.right p.sep pivot
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have go := LinkGuard.set 42 1 ((Pivot.room hq).of_le (by omega)) b
  let z := b.set 42 1
  have out : StateAt z d key q k j :=
    ⟨⟨r.out.budget,r.out.volume,r.out.diag,r.out.size,r.out.endpos,r.out.arcpos,r.out.exponent,
      r.out.ctrl,r.out.base,r.out.wire,r.out.rounds⟩,r.out.words,r.out.graph⟩
  exact ⟨z,_,(g₁.seq g₂).seq go,by omega,⟨LinkExit.set0 out 0,r.flag,r.block,r.sep,r.pivot,r.pair⟩,
    (p.keep.sub (by omega) (by omega)).trans (r.keep.sub (by omega) le_rfl),
    fun i h => (r.high i h).trans (p.high i (by omega)),rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem decrement (s : StateAt y d key q k (t+1)) (hv : d.vol ≤ q) (ht : t ≤ k) (hk : k ≤ q) :
    (Segment.assignments subArgs).RunsTo (width q) (y.set 0 0) (Arg.eval (y.set 0 0) subArgs) 2 ∧
      StateAt (Arg.eval (y.set 0 0) subArgs) d key q k t := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := Pivot.room hq
  have ok : Arg.Safe (width q) (y.set 0 0) subArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,subArgs,Function.update,s.rounds]
    exact ⟨hi.of_le (by omega),hi.of_le (by omega)⟩
  refine ⟨Segment.assign ok,⟨s.budget,s.volume,s.diag,s.size,s.endpos,s.arcpos,s.exponent,s.ctrl,
    s.base,s.wire,?_⟩,s.words,s.graph⟩
  simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,subArgs,Function.update,s.rounds]

omit [Fintype V] [DecidableEq V] in
theorem last (s : StateAt y d key q k 1)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (hs : BankAt y.mem key S (base q+16*q)) (hb : BankAt y.mem key B (base q+22*q)) :
    ∃ z u, reduce.RunsTo (width q) (y.set 0 0) z u ∧ u ≤ 78*d.vs.length+107 ∧
      LinkExit.Result y z d key q k (Indexed.Data.smaller k S B) := by
  obtain ⟨dec,a⟩ := decrement (t := 0) s hv (Nat.zero_le _) hk
  obtain ⟨z,t,g,le,r⟩ := LinkExit.exhaust (LinkExit.set0 a 0) hd hn hv hk hs hb
  have run := LinkIf.yes (by decide : (47 : Fin 48) ≠ 0) (fits_zero _) a.rounds repeatCall g
  exact ⟨z,_,dec.seq run,by omega,r.before (fun _ _ _ => rfl) (fun _ _ => rfl)⟩

theorem more (s : StateAt y d key q k (t+1))
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (ht : t ≤ k) (pos : 0 < t)
    (hs : BankAt y.mem key S (base q+16*q)) (hb : BankAt y.mem key B (base q+22*q))
    (hp : BankAt y.mem key (single v) (3*q)) :
    ∃ z u, reduce.RunsTo (width q) (y.set 0 0) z u ∧
      u ≤ 78*d.vs.length+106+100*(d.rootPair v B k).time ∧ NextRound y z d key q k t v S B := by
  obtain ⟨dec,a⟩ := decrement s hv ht hk
  obtain ⟨z,l,g,le,r⟩ := retry (LinkExit.set0 a 0) hd hn hv hk hs hb hp
  have run := LinkIf.no (by decide : (47 : Fin 48) ≠ 0) (fits_zero _)
    (mt (a.rounds.symm.trans ·) pos.ne') LinkExit.exhausted g
  exact ⟨z,_,dec.seq run,by omega,r.state,r.keep,r.high,r.again⟩

end DFVS.Flat.LinkAdvance
