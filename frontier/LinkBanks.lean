import LinkSplit
import MedianPair
import Scatter
import NetBuild

/-!
# Register convention and sparse mask transfers for a root query

The low registers are shared by all workers. The graph, budget and
counter are copied into high registers before the network calls.
The initial split places the live block and the accumulated separator
at q and 2q. They survive the construction in banks 6 and 7.
-/
namespace DFVS.Flat.LinkBanks
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (BankAt Words width GraphAt)
open Indexed (Mask)
open Pivot (base)
open NetBuild (wireBase)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {A B S : Mask V}
  {q k j u : ℕ} {y z : Data 48}

structure Loc (y : Data 48) (d : Indexed.Data V) (q k j : ℕ) : Prop where
  budget : y.regs 26 = k
  volume : y.regs 27 = q
  diag : y.regs 28 = 8*q
  size : y.regs 29 = 2*d.vs.length
  endpos : y.regs 30 = 8*q+2*d.vs.length+2*d.es.length
  arcpos : y.regs 31 = 8*q+2*d.vs.length
  exponent : y.regs 32 = width q
  ctrl : y.regs 33 = 2*2^width q
  base : y.regs 34 = Pivot.base q
  wire : y.regs 35 = wireBase q
  rounds : y.regs 47 = j

theorem Loc.frame {r : Fin 48} (h : Loc y d q k j) (hr : r.val < 26)
    (a : ∀ i : Fin 48, 26 ≤ i.val → i ≠ r → z.regs i = y.regs i) : Loc z d q k j := by
  have keep (i : Fin 48) (hi : 26 ≤ i.val) := a i hi (by omega)
  exact ⟨(keep 26 (by decide)).trans h.budget,(keep 27 (by decide)).trans h.volume,
    (keep 28 (by decide)).trans h.diag,(keep 29 (by decide)).trans h.size,
    (keep 30 (by decide)).trans h.endpos,(keep 31 (by decide)).trans h.arcpos,
    (keep 32 (by decide)).trans h.exponent,(keep 33 (by decide)).trans h.ctrl,
    (keep 34 (by decide)).trans h.base,(keep 35 (by decide)).trans h.wire,
    (keep 47 (by decide)).trans h.rounds⟩

def args : List (Arg 48) := [
  .copy 26 18,.copy 27 19,.copy 28 20,.copy 29 21,.copy 30 22,.copy 31 23,
  .copy 32 24,.copy 33 25,.const 34 43,.bin .mul 0 27 27,.bin .mul 34 34 0,
  .const 35 4,.bin .mul 35 35 27,.bin .add 35 34 35,.copy 47 14]

theorem init (h : LinkPivot.Params y d q k) (hj : y.regs 14 = j) (hq : 0 < q) :
    (Segment.assignments args).RunsTo (width q) y (Arg.eval y args) 15 ∧
    Loc (Arg.eval y args) d q k j := by
  have hi := NetMasks.room hq
  have ok : Arg.Safe (width q) y args := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,args,Function.update,h.volume]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  refine ⟨Segment.assign ok,h.budget,h.volume,h.diag,h.size,h.endpos,h.arcpos,
    h.exponent,h.ctrl,?_,?_,hj⟩
  all_goals simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,args,Function.update,h.volume,wireBase,base]

structure StateAt (y : Data 48) (d : Indexed.Data V) (key : V → ℕ) (q k j : ℕ)
    : Prop extends Loc y d q k j where
  words : Words (width q) y.mem
  graph : GraphAt y.mem key d (8*q)

def copyArgs (s t : ℕ) : List (Arg 48) := [
  .const 0 1, .copy 1 28, .copy 2 31, .const 3 s, .bin .mul 3 3 27, .const 4 t,
  .bin .mul 4 4 27, .const 5 0, .const 6 0, .const 7 0, .const 8 0]

def copy (s t : ℕ) := Link.call (Layout.low (by decide : 8+2 ≤ 48))
    (copyArgs s t) Scatter.program 0 0

theorem copy_good (s t : ℕ) : (copy s t).Good := Link.call_good _ _ Scatter.fixed.2 _ _

def copyTime (d : Indexed.Data V) := 18*d.vs.length+17

structure Copied (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j t : ℕ) (A : Mask V) : Prop where
  out : StateAt z d key q k j
  val : BankAt z.mem key A (t*q)
  frame : Slots.WritesIn y.mem z.mem (t*q) (t*q+q)

theorem Copied.keep {t : ℕ} (c : Copied y z d key q k j t A)
    (hn : Keys.Names key q) (he : u ≠ t)
    (a : BankAt y.mem key B (u*q)) : BankAt z.mem key B (u*q) := by
  rcases Nat.lt_or_gt_of_ne he with h|h
  · have l := Nat.mul_le_mul_right q h
    rw [Nat.succ_mul] at l
    exact a.frame hn.lt (c.frame.keep (.inl l))
  have l := Nat.mul_le_mul_right q h
  rw [Nat.succ_mul] at l
  exact a.frame hn.lt (c.frame.keep (.inr l))

theorem Copied.high {t : ℕ} (c : Copied y z d key q k j t A) (h : t < 8)
    (i : ℕ) (hi : 8*q ≤ i) : z.mem i = y.mem i := by
  have l := Nat.mul_le_mul_right q h
  rw [Nat.succ_mul] at l
  exact c.frame i (.inr (l.trans hi))

theorem scatter {s t : ℕ} (h : StateAt y d key q k j) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hs : s < 8) (ht : t < 8) (hne : s ≠ t)
    (a : BankAt y.mem key A (s*q)) :
    ∃ z, (copy s t).RunsTo (width q) y z (copyTime d) ∧ Copied y z d key q k j t A := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := Pivot.room hq
  have ls := Nat.mul_le_mul_right q hs
  have lt := Nat.mul_le_mul_right q ht
  rw [Nat.succ_mul] at ls lt
  have sep : s*q+q ≤ t*q ∨ t*q+q ≤ s*q := by
    rcases Nat.lt_or_gt_of_ne hne with l|l
    · exact .inl (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ l)
    exact .inr (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ l)
  have ok : Arg.Safe (width q) y (copyArgs s t) := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,copyArgs,Function.update,h.volume]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  obtain ⟨N,c⟩ := Scatter.copy hd hn.lt hn.inj sep (.inr lt)
    (hi.of_le (by unfold Indexed.Data.vol at hv; omega))
    (hi.of_le (by omega)) (hi.of_le (by omega)) h.graph.diagonal a
  let x := Scatter.entry y.mem d (8*q) (s*q) (t*q)
  have hx : x.data.Bounded (width q) := by
    refine ⟨?_,h.words⟩
    intro r
    unfold Indexed.Data.vol at hv
    fin_cases r <;> apply hi.of_le <;> simp [x,Scatter.entry,Scatter.bank] <;> omega
  have reg (r : Fin 8) :
      (Arg.eval y (copyArgs s t)).regs ((Layout.low (by decide : 8+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,Scatter.entry,Scatter.bank,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,copyArgs,Function.update,h.volume,h.diag,h.arcpos]
  obtain ⟨m,go,mem,val⟩ := c.trace
  have stop : step (width q) Scatter.program ⟨9,m⟩ = .halt 1 := by
    rw [step_halt (s := ⟨9,m⟩) (i := 0) rfl]; exact congrArg Outcome.halt val
  obtain ⟨z,run,_,hm,fr⟩ := Link.native (limit := 26) (by decide : 8+2 ≤ 48) (by decide)
    (by simp [copyArgs,Arg.dest]) Scatter.fixed.2.2 ok hx reg rfl rfl go stop 0
  have eq : z.mem = N := hm.trans mem
  rw [Link.ticks,show (copyArgs s t).length = 11 from rfl,show 11+2*(9*d.vs.length+1+1)+2 =
    copyTime d by unfold copyTime; omega] at run
  refine ⟨z,run,⟨h.toLoc.frame (by decide) fr,?_,?_⟩,?_,?_⟩
  all_goals rw [eq]
  · exact c.fits h.words (hi.of_le (by omega))
  · exact Block.HoldsList.frame h.graph (fun i l _ => c.frame i (.inr (lt.trans l)))
  · exact c.written
  exact c.frame

end DFVS.Flat.LinkBanks
