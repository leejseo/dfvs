import LinkMedian
import Regions

/-! # Linked network boundary and binary-mask operations

Addresses are expressed in units of the root volume, measured either
from zero or from the SCC workspace. Registers 14 through 16 hold the
two input addresses and the output address across the sparse clear.
-/
namespace DFVS.Flat.LinkGate
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (Words width BankAt WritesIn)
open Pivot (base)
open LinkBanks (Loc StateAt)
open LinkFlow (Keeps)
open Induce (Mem)
open Indexed (Mask)
open Gates (Gate)

variable {V : Type} {d : Indexed.Data V} {q k j : ℕ} {key : V → ℕ}
  {x y z : Data 48} {N : Mem} {g : Gate} {X Y Z : Mask V}

structure Addr where
  top : Bool
  n : ℕ

def Addr.atQ (a : Addr) (q : ℕ) := (if a.top then base q else 0)+a.n*q

def low (n : ℕ) : Addr := ⟨false,n⟩
def high (n : ℕ) : Addr := ⟨true,n⟩

def args (a b c : Addr) : List (Arg 48) := [
  .const 0 0,
  .const 14 a.n,.bin .mul 14 14 27,.bin .add 14 (if a.top then 34 else 0) 14,
  .const 15 b.n,.bin .mul 15 15 27,.bin .add 15 (if b.top then 34 else 0) 15,
  .const 16 c.n,.bin .mul 16 16 27,.bin .add 16 (if c.top then 34 else 0) 16]

def clearArgs : List (Arg 48) := [
  .const 0 0,.const 1 2,.copy 2 28,.copy 3 31,.copy 4 16,.const 5 0,.const 6 0]

def runArgs (g : Gate) : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 (if g = .boundary then 31 else 28),
  .copy 3 (if g = .boundary then 30 else 31),.copy 4 14,.copy 5 15,.copy 6 16,
  .const 7 0,.const 8 0,.const 9 0,.const 10 0,.const 11 0,.const 12 0]

def clear := Link.call (Layout.low (by decide : 6+2 ≤ 48)) clearArgs SccReset.program 0 0

def applyCall (g : Gate) :=
  Link.call (Layout.low (by decide : 12+2 ≤ 48)) (runArgs g) (Gates.program g) 0 0

def compute (g : Gate) (a b c : Addr) :=
  ((Segment.assignments (args a b c)).seq clear).seq (applyCall g)

def cost (d : Indexed.Data V) (g : Gate) := 34+2*(SccReset.cost d+Gates.cost g d)

theorem good (g : Gate) (a b c : Addr) : (compute g a b c).Good := by
  have h : clear.Good := Link.call_good _ _ SccReset.fixed.2 _ _
  exact ((Segment.assignments_good _).seq h).seq
    (Link.call_good _ _ (Gates.fixed g).2 _ _)

structure Addresses (y : Data 48) (a b c : ℕ) : Prop where
  left : y.regs 14 = a
  right : y.regs 15 = b
  target : y.regs 16 = c

set_option maxHeartbeats 950000 in
theorem setup (s : Loc y d q k j) (hq : 0 < q) (a b c : Addr)
    (ha : a.atQ q+q ≤ c.atQ q) (hb : b.atQ q+q ≤ c.atQ q)
    (hc : c.atQ q+q ≤ base q+180*q) :
    (Segment.assignments (args a b c)).RunsTo (width q) y (Arg.eval y (args a b c)) 10 ∧
    Addresses (Arg.eval y (args a b c)) (a.atQ q) (b.atQ q) (c.atQ q) ∧
    Keeps y (Arg.eval y (args a b c)) := by
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have la := Nat.le_mul_of_pos_right a.n hq
  have lb := Nat.le_mul_of_pos_right b.n hq
  have lc := Nat.le_mul_of_pos_right c.n hq
  unfold Addr.atQ at ha hb hc
  have ok : Arg.Safe (width q) y (args a b c) := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,args,Function.update,s.volume,
      apply_ite,s.base]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  refine ⟨Segment.assign ok,?_,fun i h => Arg.away _ _ _ (by simp [args,Arg.dest]; omega)⟩
  constructor
  all_goals simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,args,Function.update,s.volume,
    Addr.atQ,apply_ite,s.base]

variable {a b c : ℕ}

theorem wipe (s : Loc y d q k j) (addr : Addresses y a b c)
    (hv : d.vol ≤ q) (hm : Words (width q) y.mem) (hc : 20*q ≤ c)
    (hw : Fits (width q) (c+q))
    (h : SccReset.Cleared (width q) q (c-6*q) y.mem N key d) :
    ∃ z, clear.RunsTo (width q) y z (9+2*SccReset.cost d) ∧
      Addresses z a b c ∧ z.mem = N ∧ Keeps y z := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have ok : Arg.Safe (width q) y clearArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,clearArgs]
    exact hw.of_le (by omega)
  let x := SccReset.entry y.mem q (c-6*q) d
  have hx : x.data.Bounded (width q) :=
    SccReset.bounded hv hm (hw.of_le (by omega)) (by omega) (.refl _)
  have reg (i : Fin 6) :
      (Arg.eval y clearArgs).regs ((Layout.low (by decide : 6+2 ≤ 48)).reg i) = x.data.regs i := by
    fin_cases i <;> first | rfl | simp [x,SccReset.entry,SccReset.regs,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,clearArgs,Function.update,s.diag,s.arcpos,addr.target] <;> omega
  obtain ⟨v,go⟩ := h.trace
  let e := 8*q+2*d.vs.length
  let t := SccReset.regs N e e (c-6*q+6*q) v
  have stop : step (width q) SccReset.program ⟨6,t⟩ = .halt 0 :=
    step_halt (s := ⟨6,t⟩) (i := 0) rfl
  obtain ⟨z,run,_,eq,fr⟩ := Link.native (limit := 14) (by decide : 6+2 ≤ 48) (by decide)
    (by simp [clearArgs,Arg.dest]) SccReset.fixed.2.2 ok hx reg rfl rfl go stop 0
  rw [Link.ticks,show clearArgs.length = 7 from rfl,show 7+2*(6*d.vs.length+1+1)+2 =
    9+2*SccReset.cost d by unfold SccReset.cost; omega] at run
  exact ⟨z,run,⟨(fr 14 (by decide) (by decide)).trans addr.left,
    (fr 15 (by decide) (by decide)).trans addr.right,
    (fr 16 (by decide) (by decide)).trans addr.target⟩,eq,
    fun i h => fr i (by omega) (by omega)⟩

set_option maxHeartbeats 800000 in
theorem operate [DecidableEq V] (s : Loc y d q k j) (addr : Addresses y a b c) (hq : 0 < q)
    (h : Gates.Applied (width q) q y.mem N key d g a b c X Y) :
    ∃ z, (applyCall g).RunsTo (width q) y z (15+2*Gates.cost g d) ∧ z.mem = N ∧ Keeps y z := by
  have ok : Arg.Safe (width q) y (runArgs g) := by
    simp [Arg.Safe,Arg.safe,Arg.value,runArgs]
    exact (Pivot.room hq).of_le (by omega)
  let x := Gates.entry y.mem q d g a b c
  have reg (i : Fin 12) :
      (Arg.eval y (runArgs g)).regs ((Layout.low (by decide : 12+2 ≤ 48)).reg i) = x.data.regs i := by
    by_cases e : g = .boundary <;> fin_cases i <;> first | rfl | simp [x,Gates.entry,Gates.Bank.data,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,runArgs,Function.update,s.diag,s.arcpos,s.endpos,addr.left,
      addr.right,addr.target,Gates.cursor,Gates.pairs,Induce.diag,e]
  obtain ⟨v,go,mem,stop⟩ := h.trace
  obtain ⟨z,run,_,eq,fr⟩ := Link.native (limit := 26) (by decide : 12+2 ≤ 48) (by decide)
    (by simp [runArgs,Arg.dest]) (Gates.fixed g).2.2 ok h.start reg rfl rfl go stop 0
  rw [Link.ticks,show (runArgs g).length = 13 from rfl,
    show 13+2*(15*(Gates.pairs g d).length+1+1)+2 =
    15+2*Gates.cost g d by unfold Gates.cost; omega] at run
  exact ⟨z,run,eq.trans mem,fun i h => fr i h (by omega)⟩

structure Written (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j c : ℕ) (Z : Mask V) : Prop where
  out : StateAt z d key q k j
  frame : WritesIn y.mem z.mem c (c+q)
  result : BankAt z.mem key Z c

theorem Written.carry (h : Written y z d key q k j c Z) (hn : Keys.Names key q)
    (a : BankAt y.mem key X b) (l : b+q ≤ c) : BankAt z.mem key X b :=
  a.frame hn.lt (h.frame.keep (.inl l))

theorem execute [DecidableEq V] (s : StateAt y d key q k j) (hd : d.Valid)
    (hn : Keys.Names key q) (hv : d.vol ≤ q) (g : Gate) (a b c : Addr)
    (hx : BankAt y.mem key X (a.atQ q)) (hy : BankAt y.mem key Y (b.atQ q))
    (ha : a.atQ q+q ≤ c.atQ q) (hb : b.atQ q+q ≤ c.atQ q)
    (lo : base q ≤ c.atQ q) (hi : c.atQ q+q ≤ base q+180*q)
    (eq : Gates.value g d X Y = Z) :
    ∃ z, (compute g a b c).RunsTo (width q) y z (cost d g) ∧ Written y z d key q k j (c.atQ q) Z := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have low : 20*q ≤ base q := RegionStage.lower hq
  have hc : Fits (width q) (c.atQ q+q) := (NetMasks.room hq).of_le hi
  have fit : Fits (width q) (c.atQ q-6*q+7*q) := hc.of_le (by omega)
  obtain ⟨go,addr,keep⟩ := setup s.toLoc hq a b c ha hb hi
  have hg := LinkForward.same s.toLoc keep
  obtain ⟨P,r⟩ := SccReset.execute hd hn hv s.words fit (by omega) s.graph
  obtain ⟨u,go₀,addr',me,keep'⟩ := wipe hg addr hv s.words (by omega) hc r
  subst P
  have fr : WritesIn y.mem u.mem (c.atQ q) (c.atQ q+q) := r.frame.widen (by omega) (by omega)
  have size := Slots.length_le key d
  have gu := Block.HoldsList.frame s.graph (mem' := u.mem) (fun i _ h => fr i (.inl (by omega)))
  have hz : BankAt u.mem key Indexed.zero (c.atQ q) := by
    intro v
    have e := r.zero v
    rw [show c.atQ q-6*q+6*q+key v = key v+c.atQ q by omega] at e
    exact e
  obtain ⟨N,p⟩ := Gates.execute g hn hv r.words gu hc ha hb (by omega)
    (hx.frame hn.lt (fr.keep (.inl ha))) (hy.frame hn.lt (fr.keep (.inl hb))) hz
  obtain ⟨z,go₁,me',keep''⟩ := operate (LinkForward.same hg keep') addr' hq p
  subst N
  have run := (go.seq go₀).seq go₁
  rw [show 10+(9+2*SccReset.cost d)+(15+2*Gates.cost g d) = cost d g by unfold cost; omega] at run
  have total := fr.trans p.frame
  exact ⟨z,run,⟨LinkForward.same hg (keep'.trans keep''),p.words,
    Block.HoldsList.frame s.graph (fun i _ h => total i (.inl (by omega)))⟩,total,eq ▸ p.output⟩

end DFVS.Flat.LinkGate
