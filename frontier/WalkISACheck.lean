import WalkISAPivot

/-! # A linked check of the completed proposal -/
namespace DFVS.Flat.WalkCheck
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open Induce (Mem)
open ResidentISA (Header)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {X W : Mask V} {N : Mem}
  {y : Data 108} {q b w : ℕ}

def maskArgs : List (Arg 108) := [
  .const 0 0,.const 1 2,.const 2 8,.bin .mul 2 2 94,.bin .mul 3 1 95,
  .bin .add 3 2 3,.const 4 0,.const 5 14,.bin .mul 5 5 94,.copy 6 100,
  .const 7 0,.const 8 1,.const 9 0,.const 10 0,.const 11 0]

def check := Link.call (Layout.low (by decide : 11+2 ≤ 108))
    maskArgs CheckMask.program 0 100

theorem check_good : check.Good := Link.call_good _ _ CheckMask.fixed.2 _ _

set_option maxHeartbeats 700000 in
theorem check_run [DecidableEq V] (s : Header y d q) (hv : d.vol ≤ q)
    (hb : y.regs 100 = b) (hw : width q ≤ w)
    (e : CheckMask.Checked (width q) q 0 (14*q) b y.mem key d X W) :
    ∃ z, check.RunsTo w y z (17+2*CheckMask.cost d) ∧ z.mem = y.mem ∧
      z.regs 100 = (CheckMask.answer d X W b).toNat ∧ Header z d q := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := (NetMasks.room hq).mono hw
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe w y maskArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,maskArgs,Function.update,s.volume,s.vertices]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := CheckMask.entry y.mem d q 0 (14*q) b
  let L := Layout.low (by decide : 11+2 ≤ 108)
  have reg (i : Fin 11) : (Arg.eval y maskArgs).regs (L.reg i) = x.data.regs i := by
    fin_cases i <;> first | rfl | simp [x,CheckMask.entry,CheckMask.Bank.data,L,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,maskArgs,Function.update,s.volume,s.vertices,hb]
  obtain ⟨u,g,m,_,_,stop⟩ := e.trace
  have view : Link.View L (width q) 0 x.data (Arg.eval y maskArgs) :=
    ⟨reg,rfl,fun _ _ => by rw [Nat.zero_add,Arg.mem]; rfl⟩
  obtain ⟨z,r,post⟩ := Link.invoke (by simp [Nat.pow_le_pow_right Nat.two_pos hw] :
    0+2^width q ≤ 2^w) CheckMask.fixed.2.2 ok e.initial view g stop 100
  rw [Link.ticks,show maskArgs.length = 15 from rfl,
    show 15+2*(11*d.vs.length+2+1)+2 = 17+2*CheckMask.cost d by unfold CheckMask.cost; omega] at r
  have f (i : Fin 108) (k : 94 ≤ i.val ∧ i.val ≤ 98) : z.regs i = y.regs i := by
    apply post.away i (by omega) (by change i ≠ 12; omega)
    · intro j eq
      have he := congrArg Fin.val eq
      simp only [L,Layout.low] at he; omega
    intro a ha
    have l : a.dest.val < 12 := (show ∀ a ∈ maskArgs, a.dest.val < 12 by simp [maskArgs,Arg.dest]) a ha
    omega
  exact ⟨z,r,(post.native rfl e.initial g).trans m,post.reg,
    (f 94 (by decide)).trans s.volume,(f 95 (by decide)).trans s.vertices,
    (f 96 (by decide)).trans s.arcs,(f 97 (by decide)).trans s.exponent,
    (f 98 (by decide)).trans s.ctrl⟩

def vote := (Segment.assignments ([.const 106 0] : List (Arg 108))).seq
    (Segment.choose (.eq 104 106) (Segment.assignments [.copy 106 100]) (Segment.assignments []))

def block := (check.seq cycles).seq vote

theorem good : block.Good :=
  (check_good.seq cycles_good).seq ((Segment.assignments_good _).seq
    (Segment.Good.choose _ (Segment.assignments_good _) (Segment.assignments_good _)))

theorem vote_run :
    ∃ z, vote.RunsTo w y z 3 ∧ z.mem = y.mem ∧
      z.regs 106 = if y.regs 104 = 0 then y.regs 100 else 0 := by
  let a : List (Arg 108) := [.const 106 0]
  have ok : Arg.Safe w y a := ⟨Nat.two_pow_pos _,trivial⟩
  let x := Arg.eval y a
  have cond : (Cond.eq 104 106).Holds x ↔ y.regs 104 = 0 := Iff.rfl
  by_cases e : y.regs 104 = 0
  · have f : Arg.Safe w x [.copy 106 100] := ⟨trivial,trivial⟩
    exact ⟨_,(Segment.assign ok).seq ((Segment.assign f).yes _ (cond.mpr e)),rfl,
      by rw [if_pos e]; rfl⟩
  · have f : Arg.Safe w x [] := trivial
    exact ⟨_,(Segment.assign ok).seq ((Segment.assign f).no _ (mt cond.mp e)),rfl,
      by rw [if_neg e]; rfl⟩


variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem bill (d : Indexed.Data V) (X : Mask V) :
    17+2*CheckMask.cost d + fixedCost d X + 3 + 1 ≤ 200*CheckSet.charge d X := by
  have := GuessIsolate.time_le d X
  unfold CheckSet.charge CheckCycle.cost fixedCost cost LinkPivot.cost CutStage.moveCost CheckMask.cost
  omega

theorem execute (s : Header y d q) (hd : d.Valid) (hv : d.vol ≤ q)
    (hb : y.regs 100 = b) (hw : width q ≤ w) (hy : y.Bounded w)
    (e : CheckSet.Tested q 0 (14*q) b y.mem N key d X W) :
    ∃ z n, block.RunsTo w y z n ∧ z.mem = N ∧
      z.regs 106 = (d.checkSet W b X).val.isSome.toNat ∧
      n+1 ≤ 200*CheckSet.charge d X := by
  obtain ⟨u,g,eq,r,h⟩ := check_run s hv hb hw e.count
  have a := e.cycles
  rw [← eq] at a
  obtain ⟨x,n,k,l,m,f,u₀⟩ := cycle_run h hd hv hw ((g (Link.At.whole _)).bounded hy) a
  obtain ⟨z,t,p,v⟩ := vote_run (w:=w) (y:=x)
  refine ⟨z,_,(g.seq k).seq t,p.trans m,?_,by have := bill d X; omega⟩
  rw [v,f,u₀,r,CheckSet.agrees,← CheckCycle.agrees hd X,CheckCycle.word]
  cases ((d.isolate X).val.pivot Indexed.zero).val <;>
    cases CheckMask.answer d X W b <;> simp [PivotScan.encode]

end DFVS.Flat.WalkCheck
