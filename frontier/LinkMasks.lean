import LinkBanks

/-!
# Producing all six root-query masks from resident words

Use the two-threshold scan with threshold one on a Boolean bank. Its
strict test produces the complement without an input port. The nonstrict
test writes a temporary bank that is immediately overwritten.
-/
namespace DFVS.Flat.LinkBanks
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (BankAt Words width GraphAt)
open Indexed (Mask zero one diff)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {A B S P : Mask V}
  {q k j u : ℕ} {y z : Data 48}

def negArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.const 2 2,.copy 3 28,.copy 4 31,.const 5 6,
  .bin .mul 5 5 27,.copy 6 27,.const 7 1,.const 8 0,.const 9 0,.const 10 0,.const 11 0]

def negate := Link.call (Layout.low (by decide : 11+2 ≤ 48)) negArgs MedianPair.program 0 0

theorem neg_good : negate.Good := Link.call_good _ _ MedianPair.fixed.2 _ _

structure Negated (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (B : Mask V) : Prop where
  out : StateAt z d key q k j
  val : BankAt z.mem key (diff one B) (0*q)
  frame : Slots.WritesIn y.mem z.mem 0 (2*q)

theorem Negated.keep (c : Negated y z d key q k j B) (hn : Keys.Names key q)
    (he : 2 ≤ u) (a : BankAt y.mem key A (u*q)) : BankAt z.mem key A (u*q) :=
  a.frame hn.lt (c.frame.keep (.inr (Nat.mul_le_mul_right q he)))

theorem neg (h : StateAt y d key q k j) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (a : BankAt y.mem key B (6*q)) :
    ∃ z, negate.RunsTo (width q) y z (26*d.vs.length+19) ∧ Negated y z d key q k j B := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := Pivot.room hq
  have lo := Pivot.low hq
  have ok : Arg.Safe (width q) y negArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,negArgs,Function.update,h.volume]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let f := fun v => (B v).toNat
  obtain ⟨N,c⟩ := MedianPair.execute (a := f) (n := 1) (g := 6*q)
    hd hn hv h.words h.graph a (by omega) (by omega) (hi.of_le (by omega))
    (hi.of_le (by omega)) (by intro v; unfold f; cases B v <;> decide) (some 1) (by decide)
  let x := MedianPair.entry y.mem q (6*q) 1 d
  have reg (r : Fin 11) :
      (Arg.eval y negArgs).regs ((Layout.low (by decide : 11+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,MedianPair.entry,MedianPair.regs,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,negArgs,Function.update,h.volume,h.diag,h.arcpos]
  obtain ⟨u,v,w,go⟩ := c.trace
  let e := 8*q+2*d.vs.length
  let t := MedianPair.regs N e e (6*q) q 1 u v w
  have stop : step (width q) MedianPair.program ⟨17,t⟩ = .halt 0 :=
    step_halt (s := ⟨17,t⟩) (i := 0) rfl
  obtain ⟨z,run,_,hm,fr⟩ := Link.native (limit := 26) (by decide : 11+2 ≤ 48) (by decide)
    (by simp [negArgs,Arg.dest]) MedianPair.fixed.2.2 ok c.initial reg rfl rfl go stop 0
  change z.mem = N at hm
  rw [Link.ticks,show negArgs.length = 13 from rfl,
    show 13+2*(13*d.vs.length+1+1)+2 = 26*d.vs.length+19 by omega] at run
  refine ⟨z,run,⟨h.toLoc.frame (by decide) fr,hm.symm ▸ c.words,hm.symm ▸ c.graph⟩,?_,?_⟩
  · intro i
    rw [hm,zero_mul,c.left]
    simp [RamMedian.pair,RamMedian.side,f,diff,one]
  rw [hm]
  exact c.frame

/-- The two high masks are needed for interpreting a failed flow and
for computing the next regions after a successful median. -/
structure Masks (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (S B P : Mask V) : Prop where
  out : StateAt z d key q k j
  w : BankAt z.mem key (diff one B) 0
  s : BankAt z.mem key P q
  t : BankAt z.mem key zero (2*q)
  u : BankAt z.mem key P (3*q)
  i : BankAt z.mem key zero (4*q)
  drop : BankAt z.mem key zero (5*q)
  block : BankAt z.mem key B (6*q)
  sep : BankAt z.mem key S (7*q)
  high : ∀ i, 8*q ≤ i → z.mem i = y.mem i

def install :=
  let saved := (copy 1 6).seq (copy 2 7)
  let zeros := ((saved.seq (copy 0 2)).seq (copy 0 4)).seq (copy 0 5)
  (zeros.seq negate).seq (copy 3 1)

def masks := (copy 2 3).seq install

theorem install_good : install.Good := by
  have a := (copy_good 1 6).seq (copy_good 2 7)
  have b := ((a.seq (copy_good 0 2)).seq (copy_good 0 4)).seq (copy_good 0 5)
  exact (b.seq neg_good).seq (copy_good 3 1)

theorem good : masks.Good := (copy_good 2 3).seq install_good

theorem size : masks.size = 282 := rfl

set_option maxHeartbeats 500000 in
theorem prepare (h : StateAt y d key q k j) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (a : BankAt y.mem key zero 0)
    (b : BankAt y.mem key B q) (s : BankAt y.mem key S (2*q))
    (p : BankAt y.mem key P (3*q)) :
    ∃ z, install.RunsTo (width q) y z (134*d.vs.length+121) ∧ Masks y z d key q k j S B P := by
  have aa : BankAt y.mem key zero (0*q) := by simpa using a
  have bb : BankAt y.mem key B (1*q) := by simpa using b
  obtain ⟨_,r1,c1⟩ := scatter (t := 6) h hd hn hv (by decide) (by decide) (by decide) bb
  obtain ⟨_,r2,c2⟩ := scatter (t := 7) c1.out hd hn hv (by decide) (by decide)
    (by decide) (c1.keep hn (by decide) s)
  have a2 := c2.keep hn (by decide) (c1.keep hn (by decide) aa)
  obtain ⟨_,r3,c3⟩ := scatter (t := 2) c2.out hd hn hv (by decide) (by decide) (by decide) a2
  obtain ⟨_,r4,c4⟩ := scatter (t := 4) c3.out hd hn hv (by decide) (by decide)
    (by decide) (c3.keep hn (by decide) a2)
  obtain ⟨_,r5,c5⟩ := scatter (t := 5) c4.out hd hn hv (by decide) (by decide)
    (by decide) (c4.keep hn (by decide) (c3.keep hn (by decide) a2))
  have b5 := c5.keep hn (by decide) (c4.keep hn (by decide) (c3.keep hn (by decide)
    (c2.keep hn (by decide) c1.val)))
  have p5 := c5.keep hn (by decide) (c4.keep hn (by decide) (c3.keep hn (by decide)
    (c2.keep hn (by decide) (c1.keep hn (by decide) p))))
  obtain ⟨_,r6,c6⟩ := neg c5.out hd hn hv b5
  have p6 := c6.keep hn (by decide) p5
  obtain ⟨z,r7,c7⟩ := scatter (t := 1) c6.out hd hn hv (by decide) (by decide) (by decide) p6
  have run := (((((r1.seq r2).seq r3).seq r4).seq r5).seq r6).seq r7
  rw [show copyTime d+copyTime d+copyTime d+copyTime d+copyTime d+
    (26*d.vs.length+19)+copyTime d = 134*d.vs.length+121 by unfold copyTime; omega] at run
  refine ⟨z,run,c7.out,by simpa using c7.keep hn (by decide) c6.val,by simpa using c7.val,
    ?_,c7.keep hn (by decide) p6,?_,?_,c7.keep hn (by decide) (c6.keep hn (by decide) b5),?_,?_⟩
  · exact c7.keep hn (by decide) (c6.keep hn (by decide)
      (c5.keep hn (by decide) (c4.keep hn (by decide) c3.val)))
  · exact c7.keep hn (by decide) (c6.keep hn (by decide) (c5.keep hn (by decide) c4.val))
  · exact c7.keep hn (by decide) (c6.keep hn (by decide) c5.val)
  · exact c7.keep hn (by decide) (c6.keep hn (by decide) (c5.keep hn (by decide)
      (c4.keep hn (by decide) (c3.keep hn (by decide) c2.val))))
  intro i hi
  rw [c7.high (by decide) i hi,c6.frame i (.inr (by omega)),c5.high (by decide) i hi,
    c4.high (by decide) i hi,c3.high (by decide) i hi,c2.high (by decide) i hi,c1.high (by decide) i hi]

theorem execute (h : StateAt y d key q k j) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (a : BankAt y.mem key zero 0)
    (b : BankAt y.mem key B q) (s : BankAt y.mem key S (2*q)) :
    ∃ z, masks.RunsTo (width q) y z (152*d.vs.length+138) ∧ Masks y z d key q k j S B S := by
  have aa : BankAt y.mem key zero (0*q) := by simpa using a
  have bb : BankAt y.mem key B (1*q) := by simpa using b
  obtain ⟨_,r,c⟩ := scatter (t := 3) h hd hn hv (by decide) (by decide) (by decide) s
  obtain ⟨z,t,hz⟩ := prepare c.out hd hn hv (by simpa using c.keep hn (by decide) aa)
    (B := B) (by simpa using c.keep hn (by decide) bb) (c.keep hn (by decide) s) c.val
  have run := r.seq t
  rw [show copyTime d+(134*d.vs.length+121) = 152*d.vs.length+138 by unfold copyTime; omega] at run
  exact ⟨z,run,hz.out,hz.w,hz.s,hz.t,hz.u,hz.i,hz.drop,hz.block,hz.sep,fun i hi =>
    (hz.high i hi).trans (c.high (by decide) i hi)⟩

end DFVS.Flat.LinkBanks
