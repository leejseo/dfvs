import LinkDivision
import LinkIf

/-! # Placing a selected plan or the next block in the three low banks

Positive source indices refer to banks above the SCC workspace. Index
zero instructs the machine to clear a high temporary bank, then copy it.
The three destinations are 0, q and 2q. No mask is supplied by a port.
-/
namespace DFVS.Flat.LinkPlace
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (Words GraphAt BankAt width Keep)
open Pivot (base)
open LinkBanks (StateAt Loc)
open LinkFlow (Keeps)
open Indexed (Mask zero)
open LinkGate (low high)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {A B S : Mask V}
  {q k j l m i : ℕ} {x y z : Data 48}

def wipe := (Segment.assignments (LinkGate.args (low 0) (low 0) (high 23))).seq LinkGate.clear

def put (m l : ℕ) :=
  if m = 0 then wipe.seq (LinkFilter.copy 23 l) else LinkFilter.copy m l

def send (m n : ℕ) := ((put m 0).seq (put n 1)).seq (LinkFilter.copy 16 2)

theorem put_good (m l : ℕ) : (put m l).Good := by
  have g : LinkGate.clear.Good := Link.call_good _ _ SccReset.fixed.2 _ _
  have w : wipe.Good := (Segment.assignments_good _).seq g
  unfold put
  split
  · exact w.seq (LinkFilter.copy_good _ _)
  exact LinkFilter.copy_good _ _

theorem good (m n : ℕ) : (send m n).Good :=
  ((put_good _ _).seq (put_good _ _)).seq (LinkFilter.copy_good _ _)

def Source (y : Data 48) (key : V → ℕ) (A : Mask V) (q m : ℕ) :=
  if m = 0 then A = zero else BankAt y.mem key A (base q+m*q)


theorem zero_run (s : StateAt y d key q k j) (hd : d.Valid)
    (hn : Keys.Names key q) (hv : d.vol ≤ q) :
    ∃ z, wipe.RunsTo (width q) y z (23+12*d.vs.length) ∧
      StateAt z d key q k j ∧ Keeps y z ∧ Slots.WritesIn y.mem z.mem
        (base q+23*q) (base q+24*q) ∧ BankAt z.mem key zero (base q+23*q) := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have big := Pivot.low hq
  obtain ⟨go,addr,fr⟩ := LinkGate.setup s.toLoc hq (low 0) (low 0) (high 23)
    (by simp [low,high,LinkGate.Addr.atQ]; omega)
    (by simp [low,high,LinkGate.Addr.atQ]; omega)
    (by simp [high,LinkGate.Addr.atQ]; omega)
  have reg := LinkForward.same s.toLoc fr
  simp [low,high,LinkGate.Addr.atQ] at addr
  obtain ⟨T,c⟩ := SccReset.execute (b := base q+23*q-6*q)
    hd hn hv s.words (hi.of_le (by omega)) (by omega) s.graph
  obtain ⟨z,w,_,eq,f⟩ := LinkGate.wipe reg addr hv s.words (by omega) (hi.of_le (by omega)) c
  subst T
  have run := go.seq w
  rw [show 10+(9+2*SccReset.cost d) = 23+12*d.vs.length by unfold SccReset.cost; omega] at run
  have frame : Slots.WritesIn y.mem z.mem (base q+23*q) (base q+24*q) :=
    c.frame.widen (by omega) (by omega)
  refine ⟨z,run,⟨LinkForward.same reg f,c.words,?_⟩,fr.trans f,frame,?_⟩
  · have l := Slots.length_le key d
    exact Block.HoldsList.frame s.graph (fun t _ h => frame t (.inl (by omega)))
  · intro v
    have h := c.zero v
    rw [show base q+23*q-6*q+6*q+key v = key v+(base q+23*q) by omega] at h
    exact h

structure Put (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j l : ℕ) (A : Mask V) : Prop where
  out : StateAt z d key q k j
  same : Keeps y z
  keep : ∀ i, i < base q+23*q → i < l*q ∨ l*q+q ≤ i → z.mem i = y.mem i
  high : ∀ i, base q+24*q ≤ i → z.mem i = y.mem i
  result : BankAt z.mem key A (l*q)

theorem store (s : StateAt y d key q k j) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hm : m ≤ 22) (hl : l ≤ 1) (src : Source y key A q m) :
    ∃ z t, (put m l).RunsTo (width q) y z t ∧ t ≤ 30*d.vs.length+41 ∧ Put y z d key q k j l A := by
  have tl : l*q+q ≤ 2*q := by have := Nat.mul_le_mul_right q hl; omega
  unfold Source at src
  unfold put
  by_cases e : m = 0
  · rw [if_pos e] at src ⊢
    subst A
    obtain ⟨a,g₁,u,k₁,f₁,c⟩ := zero_run s hd hn hv
    obtain ⟨z,g₂,p,k₂,f₂,out⟩ := LinkFilter.transfer u hd hn hv (by decide : 23 < 180) (by omega : l < 8) c
    refine ⟨z,_,g₁.seq g₂,?_,p,k₁.trans k₂,?_,?_,out⟩
    · unfold LinkFilter.copyTime; omega
    · exact fun i h hi => (f₂ i hi).trans (f₁ i (.inl h))
    exact fun i h => (f₂ i (.inr (by omega))).trans (f₁ i (.inr h))
  rw [if_neg e] at src ⊢
  obtain ⟨z,g,p,k',f,out⟩ := LinkFilter.transfer s hd hn hv (by omega : m < 180) (by omega : l < 8) src
  exact ⟨z,_,g,by unfold LinkFilter.copyTime; omega,p,k',fun i _ => f i,
    fun i h => f i (.inr (by omega)),out⟩

theorem Put.move (h : Put y z d key q k j l A) (hn : Keys.Names key q)
    (hq : 0 < q) (hl : l ≤ 1) (hm : m ≤ 22)
    (a : BankAt y.mem key B (base q+m*q)) : BankAt z.mem key B (base q+m*q) := by
  have := Pivot.low hq
  have t := Nat.mul_le_mul_right q hl
  have b := Nat.mul_le_mul_right q hm
  exact a.frame hn.lt (fun i l r => h.keep i (by omega) (.inr (by omega)))

theorem Put.carry (h : Put y z d key q k j l A) (hn : Keys.Names key q)
    (hq : 0 < q) (hl : l ≤ 1) (hm : m ≤ 22)
    (a : Source y key B q m) : Source z key B q m := by
  unfold Source at *
  by_cases e : m = 0
  · rw [if_pos e] at a ⊢
    exact a
  rw [if_neg e] at a ⊢
  exact h.move hn hq hl hm a

structure Placed (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (S A B : Mask V) : Prop where
  out : StateAt z d key q k j
  same : Keeps y z
  sep : BankAt z.mem key S (2*q)
  left : BankAt z.mem key A 0
  right : BankAt z.mem key B q
  keep : Keep y.mem z.mem (3*q) (base q+23*q)
  high : ∀ i, base q+24*q ≤ i → z.mem i = y.mem i

theorem execute {n : ℕ} (s : StateAt y d key q k j) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hm : m ≤ 22) (hl : n ≤ 22)
    (sep : BankAt y.mem key S (base q+16*q)) (a : Source y key A q m) (b : Source y key B q n) :
    ∃ z t, (send m n).RunsTo (width q) y z t ∧ t ≤ 78*d.vs.length+100 ∧ Placed y z d key q k j S A B := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  obtain ⟨u,_,g₁,l₁,c₁⟩ := store s hd hn hv hm (by decide : 0 ≤ 1) a
  obtain ⟨x,_,g₂,l₂,c₂⟩ := store c₁.out hd hn hv hl (by decide : 1 ≤ 1)
    (c₁.carry hn hq (by decide) hl b)
  have ready := c₂.move hn hq (by decide) (by decide : 16 ≤ 22)
    (c₁.move hn hq (by decide) (by decide : 16 ≤ 22) sep)
  obtain ⟨z,g₃,p,k₃,f₃,out⟩ := LinkFilter.transfer c₂.out hd hn hv
    (by decide : 16 < 180) (by decide : 2 < 8) ready
  have left := c₁.result
  have right := c₂.result
  rw [zero_mul] at left
  rw [one_mul] at right
  refine ⟨z,_,(g₁.seq g₂).seq g₃,?_,p,(c₁.same.trans c₂.same).trans k₃,out,?_,?_,?_,?_⟩
  · unfold LinkFilter.copyTime; omega
  · exact left.frame hn.lt (fun i l r => (f₃ i (.inl (by omega))).trans
      (c₂.keep i (by omega) (.inl (by omega))))
  · exact right.frame hn.lt (f₃.keep (.inl (by omega)))
  · exact fun i l r => (f₃ i (.inr (by omega))).trans ((c₂.keep i r (.inr (by omega))).trans
      (c₁.keep i r (.inr (by omega))))
  exact fun i h => (f₃ i (.inr (by omega))).trans ((c₂.high i h).trans (c₁.high i h))

end DFVS.Flat.LinkPlace
