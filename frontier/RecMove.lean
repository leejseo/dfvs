import LinkRawSplit
import Schedule

/-! # Moving graph records and sparse masks between recursive frames -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Arg Segment Layout)
open Slots (Words width BankAt GraphAt Space WritesIn Keep)
open LinkFlow (Keeps)
open Indexed (Mask Division)

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {A : Mask V}
  {q w j s t i : ℕ} {y z : Data 48}

structure Moved (w : ℕ) (y z : Data 48) (a b : ℕ) : Prop where
  same : Keeps y z
  words : Words w z.mem
  frame : WritesIn y.mem z.mem a b

/-- The input and output addresses and the two list lengths are supplied
by actual registers. They may already be in the caller's saved bank. -/
def graphArgs (a b n m : Fin 48) : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 a,.bin .add 3 n m,.bin .add 3 3 3,
  .bin .add 3 2 3,.copy 4 b,.const 5 0,.const 6 0]

def graph (a b n m : Fin 48) :=
  Link.call (Layout.low (by decide : 6+2 ≤ 48)) (graphArgs a b n m) Copy.program 0 0

theorem graph_good (a b n m : Fin 48) : (graph a b n m).Good :=
  Link.call_good _ _ Copy.fixed.2 _ _

def graphTime (d : Indexed.Data V) := 24*(d.vs.length+d.es.length)+15

set_option maxHeartbeats 750000 in
theorem moveGraph (a b n m : Fin 48) (ahi : 24 ≤ a.val) (bhi : 24 ≤ b.val)
    (nhi : 24 ≤ n.val) (mhi : 24 ≤ m.val)
    (ha : y.regs a = s) (hb : y.regs b = t)
    (hn : y.regs n = d.vs.length) (hm : y.regs m = d.es.length)
    (hw : Words w y.mem) (hv : d.vol ≤ q)
    (hs : Fits w (s+2*q)) (ht : Fits w (t+2*q))
    (sep : s+2*q ≤ t ∨ t+2*q ≤ s) (hg : GraphAt y.mem key d s) :
    ∃ z, (graph a b n m).RunsTo w y z (graphTime d) ∧
      Moved w y z t (t+2*q) ∧ GraphAt z.mem key d t ∧
      z.regs 24 = y.regs 24 ∧ z.regs 25 = y.regs 25 := by
  have l := Slots.length_le key d
  have small := hv
  unfold Indexed.Data.vol at small
  have ok : Arg.Safe w y (graphArgs a b n m) := by
    simp (disch := omega) [graphArgs,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,
      Function.update_of_ne,ha,hn,hm]
    repeat' first | apply And.intro | exact hs.of_le (by omega)
  have h1 := hs.of_le (by omega : 1 ≤ _)
  have h₂ : Fits w (s+(Induce.pack key d).length) := hs.of_le (by omega)
  have h₃ : Fits w (t+(Induce.pack key d).length) := ht.of_le (by omega)
  obtain ⟨N,c⟩ := Copy.copy hg (by omega) h₂ h₃
  let x := (Copy.entry y.mem s t (Induce.pack key d).length).data
  have hx : x.Bounded w := Copy.bounded hw h1 h₂ h₃ (.refl _)
  have reg (r : Fin 6) :
      (Arg.eval y (graphArgs a b n m)).regs ((Layout.low (by decide : 6+2 ≤ 48)).reg r)
        = x.regs r := by
    fin_cases r <;> first | rfl | simp (disch := omega) [x,Copy.entry,Copy.Bank.data,
      Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,graphArgs,Function.update_of_ne,
      ha,hb,hn,hm,Induce.length_pack] <;> omega
  obtain ⟨v,go⟩ := c.trace
  let endB := Copy.Bank.mk N (s+(Induce.pack key d).length) (s+(Induce.pack key d).length)
    (t+(Induce.pack key d).length) v
  have stop : step w Copy.program ⟨6,endB.data⟩ = .halt endB.j :=
    step_halt (s := ⟨6,endB.data⟩) (i := 4) rfl
  obtain ⟨z,run,_,eq,fr⟩ := Link.native (limit := 24) (by decide : 6+2 ≤ 48) (by decide)
    (by simp [graphArgs,Arg.dest]) Copy.fixed.2.2 ok hx reg rfl rfl go stop 0
  change z.mem = N at eq
  clear go
  subst N
  rw [Link.ticks,show (graphArgs a b n m).length = 9 from rfl,Induce.length_pack,
    show 9+2*(6*(2*d.vs.length+2*d.es.length)+1+1)+2 = graphTime d by unfold graphTime; omega] at run
  exact ⟨z,run,⟨fun i h => fr i (by omega) (by omega),c.fits hw h1,
    fun i h => c.written.away i (by omega)⟩,c.written.held,
    fr _ (by decide) (by decide),fr _ (by decide) (by decide)⟩

def scatterArgs (g n a b : Fin 48) (l r : ℕ) : List (Arg 48) := [
  .const 0 1,.copy 1 g,.bin .add 2 n n,.bin .add 2 1 2,
  .const 3 l,.bin .mul 3 3 27,.bin .add 3 a 3,
  .const 4 r,.bin .mul 4 4 27,.bin .add 4 b 4,
  .const 5 0,.const 6 0,.const 7 0,.const 8 0]

def scatter (g n a b : Fin 48) (l r : ℕ) :=
  Link.call (Layout.low (by decide : 8+2 ≤ 48)) (scatterArgs g n a b l r) Scatter.program 0 0

theorem scatter_good (g n a b : Fin 48) (l r : ℕ) : (scatter g n a b l r).Good :=
  Link.call_good _ _ Scatter.fixed.2 _ _

def scatterTime (d : Indexed.Data V) := 18*d.vs.length+20

set_option maxHeartbeats 1400000 in
theorem moveMask (g n a b : Fin 48) (l r : ℕ)
    (ghi : 26 ≤ g.val) (nhi : 26 ≤ n.val) (ahi : 26 ≤ a.val) (bhi : 26 ≤ b.val)
    (hg : y.regs g = i) (hl : y.regs n = d.vs.length)
    (ha : y.regs a+l*q = s) (hb : y.regs b+r*q = t) (hq : y.regs 27 = q)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hw : Words w y.mem) (hi : Fits w (i+2*q))
    (hs : Fits w (s+q)) (ht : Fits w (t+q))
    (sep : s+q ≤ t ∨ t+q ≤ s) (dis : i+2*q ≤ t ∨ t+q ≤ i)
    (graphAt : GraphAt y.mem key d i) (mask : BankAt y.mem key A s) :
    ∃ z, (scatter g n a b l r).RunsTo w y z (scatterTime d) ∧
      Moved w y z t (t+q) ∧ BankAt z.mem key A t := by
  have small := hv
  unfold Indexed.Data.vol at small
  have le : l ≤ l*q := Nat.le_mul_of_pos_right _ (by omega)
  have re : r ≤ r*q := Nat.le_mul_of_pos_right _ (by omega)
  have ok : Arg.Safe w y (scatterArgs g n a b l r) := by
    simp (disch := omega) [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,scatterArgs,
      Function.update_of_ne,hq,hg,hl,ha,hb]
    unfold Fits at *; omega
  obtain ⟨N,c⟩ := Scatter.copy hd hn.lt hn.inj sep (by omega) (hi.of_le (by omega)) hs ht
    graphAt.diagonal mask
  let x := Scatter.entry y.mem d i s t
  have hx : x.data.Bounded w :=
    Scatter.bounded hw (hi.of_le (by omega)) (hi.of_le (by omega)) hs ht (.refl _)
  have reg (u : Fin 8) :
      (Arg.eval y (scatterArgs g n a b l r)).regs ((Layout.low (by decide : 8+2 ≤ 48)).reg u) =
      x.data.regs u := by
    fin_cases u <;> first | rfl | simp (disch := omega) [x,Scatter.entry,Scatter.bank,
      Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,scatterArgs,
      Function.update_of_ne,hq,hg,hl,ha,hb,two_mul]
  obtain ⟨p,go,mem,val⟩ := c.trace
  have stop : step w Scatter.program ⟨9,p⟩ = .halt 1 := by
    rw [step_halt (s := ⟨9,p⟩) (i := 0) rfl]; exact congrArg Outcome.halt val
  obtain ⟨z,run,_,eq,fr⟩ := Link.native (limit := 26) (by decide : 8+2 ≤ 48) (by decide)
    (by simp [scatterArgs,Arg.dest]) Scatter.fixed.2.2 ok hx reg rfl rfl go stop 0
  have me : z.mem = N := eq.trans mem
  clear mem
  subst N
  rw [Link.ticks,show (scatterArgs g n a b l r).length = 14 from rfl,
    show 14+2*(9*d.vs.length+1+1)+2 = scatterTime d by unfold scatterTime; omega] at run
  exact ⟨z,run,⟨fun i h => fr i h (by omega),c.fits hw (hi.of_le (by omega)),c.frame⟩,c.written⟩

end DFVS.Flat.RecRAM
