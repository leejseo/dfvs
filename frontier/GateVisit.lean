import GateMove

/-!
# One visit of the terminal subset counter

The fixed program controls the path countdown and records the first
requested hit. The only call in the countdown is a witness test.
-/
namespace DFVS.Flat.GateMachine
open Cslib.WordRAM
open Induce (Mem)
open Indexed (Mask Code zero)
open Slots (BankAt Words GraphAt width WritesIn Keep)
open Indexed.Data (anyPath)

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V}
  {a : Config} {w t j i pc : ℕ} {b y z : Bank} {M N : Mem}
  {W S T X : Mask V} {r : ℕ × Mask V}

structure Holds (a : Config) (w : ℕ) (key : V → ℕ) (d : Indexed.Data V)
    (X : Mask V) (r : ℕ × Mask V) (b : Bank) : Prop where
  words : Words (width a.q) b.mem
  graph : GraphAt b.mem key d (8*a.q)
  subset : BankAt b.mem key X (6*a.q)
  card : b.c = (d.card X).val
  rank : b.k = r.1
  answer : BankAt b.mem key r.2 (7*a.q)
  fit : Fits w b.k

def Retains (a : Config) (b z : Bank) := Keep b.mem z.mem (8*a.q) (Pivot.base a.q)

theorem Retains.trans (u : Retains a b y) (v : Retains a y z) : Retains a b z :=
  Keep.trans u v

theorem Retains.refl (a : Config) (b : Bank) : Retains a b b := Keep.refl _ _ _

theorem Holds.frame (h : Holds a w key d X r b) (ee : z.mem = b.mem)
    (hc : z.c = b.c) (hk : z.k = b.k) : Holds a w key d X r z :=
  ⟨ee.symm ▸ h.words,ee.symm ▸ h.graph,ee.symm ▸ h.subset,hc.trans h.card,hk.trans h.rank,
    ee.symm ▸ h.answer,hk.symm ▸ h.fit⟩

theorem Holds.back (h : Holds a w key d X r b) (g : Ready a w key d)
    (hs : GateLive.Safe a.q b.mem N) (wn : Words (width a.q) N)
    (gn : GraphAt N key d (8*a.q)) (u : ℕ) : Holds a w key d X r {b with mem := N, u := u} := by
  refine ⟨wn,gn,hs.bank g.hn h.subset,h.card,h.rank,?_,h.fit⟩
  have hq : 0 < a.q := lt_of_lt_of_le (Nat.succ_pos _) g.hv
  have := Pivot.low hq
  exact h.answer.frame g.hn.lt (Keep.sub hs (by omega) (by omega))

def reply (flag : Bool) := if flag then 13 else 27

variable [Fintype V] [DecidableEq V]

theorem anyWalk (g : Ready a w key d) (h : Holds a w key d X r b)
    (W S T : Mask V) (j : ℕ) (hj : b.v = j) (ff : Fits w j) :
    let f := anyPath (d.witness W S T a.p X) j
    ∃ z t, Trace w a key d W S T 9 b (reply f.val) z t ∧ Holds a w key d X r z ∧
      Retains a b z ∧ t ≤ 30*f.time := by
  induction j generalizing b with
  | zero =>
    exact ⟨b,1,.run (stop hj) (Keep.refl _ _ _),h,.refl _ _,show 1 ≤ 30*1 by decide⟩
  | succ j ih =>
    let u := {b with v := j}
    have step : Run w a 9 b 41 u 3 := by
      have go := nextTicket (b := b) (a := a) (show b.v ≠ 0 by omega) (hj.symm ▸ ff)
      rw [hj,Nat.add_sub_cancel] at go
      exact go
    obtain ⟨N,n⟩ := GateLive.execute g.hd g.hn g.hv g.hp h.words h.graph W S T h.subset j
    let bit := (d.witness W S T a.p X j).val
    let v := {u with mem := N, u := bit.toNat}
    have front : Trace w a key d W S T 9 b 12 v (3+fee d W S T a.p X j) :=
      .seq (.run step (Keep.refl _ _ _)) (.call n ⟨g.hd,g.hn,g.hv,h.words,h.graph⟩)
    have hu : Holds a w key d X r u := h.frame rfl rfl rfl
    have held : Holds a w key d X r v := hu.back g n.stable n.words n.graph _
    have fr : Retains a b v := Keep.sub n.stable (by omega) le_rfl
    have fuel := fee_le g.hd W S T a.p X j
    simp only [anyPath,Code.val_bind,Code.time_bind]
    by_cases ok : (d.witness W S T a.p X j).val = true
    · have ret : Run w a 12 v 13 v 1 := accept (by change bit.toNat = 1; rw [show bit = true from ok]; rfl)
      rw [if_pos ok]
      exact ⟨_,_,front.seq (.run ret (Keep.refl _ _ _)),held,fr,by omega⟩
    · have ret : Run w a 12 v 9 v 1 := retry (by change bit.toNat = 0; rw [show bit = false by exact Bool.eq_false_iff.mpr ok]; rfl)
      obtain ⟨z,t,more,hold,keep,le⟩ := ih held rfl (ff.of_le (by omega))
      rw [if_neg ok]
      exact ⟨_,_,(front.seq (.run ret (Keep.refl _ _ _))).seq more,hold,fr.trans keep,by omega⟩

omit [Fintype V] [DecidableEq V] in
private theorem award (g : Ready a w key d) (h : Holds a w key d X r b) :
    ∃ z t, Run w a 13 b 27 z t ∧ Holds a w key d X (Indexed.Data.chooseStep r X) z ∧
      Retains a b z ∧ t ≤ 9*d.vs.length+5 := by
  have hk := h.rank
  rcases Nat.lt_trichotomy b.k 1 with small|hit|more
  · have x : Indexed.Data.chooseStep r X = r := by
      obtain ⟨j,Y⟩ := r
      change b.k = j at hk
      have e : j = 0 := by omega
      simp [Indexed.Data.chooseStep,e]
    rw [x]
    exact ⟨_,_,saved (by omega),h,.refl _ _,by omega⟩
  · let u := {b with k := 0}
    obtain ⟨z,t,c,k,out,wn,fr⟩ := capture (b := u) g h.graph h.subset h.words
    have eq : Indexed.Data.chooseStep r X = (0,X) := by
      simp [Indexed.Data.chooseStep,show r.1 = 1 by omega]
    rw [eq]
    refine ⟨z,_,(select hit).trans t,⟨wn,?_,?_,c.trans h.card,k,out,?_⟩,fr.keep (.inr le_rfl),
      by omega⟩
    · exact Block.HoldsList.frame h.graph fun _ l _ => fr _ (.inr l)
    · exact h.subset.frame g.hn.lt (fr.keep (.inl (by omega)))
    · exact (show z.k = 0 from k).symm ▸ fits_zero _
  · have eq : Indexed.Data.chooseStep r X = (r.1-1,r.2) := by
      simp [Indexed.Data.chooseStep,show r.1 ≠ 1 by omega]
    rw [eq]
    exact ⟨_,_,consume more h.fit,
      ⟨h.words,h.graph,h.subset,h.card,congrArg (·-1) hk,h.answer,h.fit.of_le (Nat.sub_le _ _)⟩,
      Keep.refl _ _ _,by omega⟩

theorem visit (g : Ready a w key d) (h : Holds a w key d X r b) (W S T : Mask V) :
    let f := GateFilter.choose d W S T a.p a.s r X
    ∃ z t, Trace w a key d W S T 0 b 28 z t ∧ Holds a w key d X f.val z ∧
      Retains a b z ∧ z.i = a.e ∧ t + 18 ≤ 30*f.time := by
  simp only [GateFilter.choose,Code.val_bind,Code.time_bind,Code.val_pure,Code.time_pure,
    Indexed.Data.test,Indexed.Data.time_card]
  by_cases c : (d.card X).val = a.s
  · simp only [c,if_true,Code.val_bind,Indexed.Data.val_radix,Code.time_bind]
    have cost : (Indexed.Data.radix a.p).time = a.p+1 := Code.time_clock _ _ _
    let u := {b with u := 0, v := 4^a.p}
    have hu : Holds a w key d X r u := h.frame rfl rfl rfl
    have first : Run w a 0 b 9 u (5*a.p+4) := beginCount g.power (h.card.trans c)
    obtain ⟨z,t,go,held,frame,le⟩ := anyWalk g hu W S T (4^a.p) rfl g.power
    have fr : Retains a b z := frame
    split
    next ok =>
      rw [ok] at go
      obtain ⟨y,k,run,hold,keep,lt⟩ := award g held
      have tr := (Trace.run first (Keep.refl _ _ _)).seq go
      exact ⟨_,_,((tr.seq (.run run keep)).seq (.run (reset y) (Keep.refl _ _ _))),
        hold.frame rfl rfl rfl,fr.trans keep,rfl,by omega⟩
    next fail =>
      rw [Bool.eq_false_iff.mpr fail] at go
      exact ⟨_,_,((Trace.run first (Keep.refl _ _ _)).seq go).seq (.run (reset z) (Keep.refl _ _ _)),held.frame rfl rfl rfl,
        fr,rfl,by omega⟩
  · simp only [c,if_false,Code.val_pure,Code.time_pure,Bool.false_eq_true]
    exact ⟨_,_,.run ((mismatch (show b.c ≠ a.s from fun he => c (h.card.symm.trans he))).trans
      (reset b)) (Keep.refl _ _ _),h.frame rfl rfl rfl,Keep.refl _ _ _,rfl,by omega⟩

end DFVS.Flat.GateMachine
