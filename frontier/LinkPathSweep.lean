import LinkPathNet

/-! # Linked side extraction and the successful reverse branch -/
namespace DFVS.Flat.LinkPath
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width)
open Indexed (Mask)
open LinkBanks (Loc)
open Pivot (base)
open NetBuild (wireBase)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W S T U I D : Mask V}
  {q k j : ℕ} {y z : Data 48} {N : Mem}

def readArgs : List (Arg 48) := [
  .const 0 1, .const 1 2, .copy 2 28, .copy 3 31, .const 4 24,
  .bin .mul 4 4 27, .bin .add 4 34 4, .const 5 0, .const 6 0, .const 7 0]

def read := Link.call (Layout.low (by decide : 7+2 ≤ 48)) readArgs FarSide.program 0 25
def success := LinkBack.back.seq read
def core := (LinkWires.emit.seq LinkForward.forward).seq (LinkGuard.onSuccess success)

theorem core_good : core.Good :=
  (LinkWires.good.seq LinkForward.good).seq
    (LinkGuard.good (LinkBack.good.seq (Link.call_good _ _ FarSide.fixed.2 _ _)))

theorem read_run (s : Loc y d q k j) (hq : 0 < q) (h : FarSide.Written q y.mem N key d) :
    ∃ z, read.RunsTo (width q) y z (12+2*FarSide.cost d) ∧ z.mem = N ∧ z.regs 25 = 1 := by
  have hi := NetMasks.room hq
  have ok : Arg.Safe (width q) y readArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,readArgs,Function.update,s.volume,s.base,base]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  have reg (r : Fin 7) :
      (Arg.eval y readArgs).regs ((Layout.low (by decide : 7+2 ≤ 48)).reg r) =
      (FarSide.entry y.mem d q).data.regs r := by
    fin_cases r <;> first | rfl | simp [FarSide.entry,FarSide.regs,FarSide.parent,Layout.low,
      Arg.eval,Arg.assign,Arg.value,Arg.dest,readArgs,Function.update,s.volume,s.diag,s.arcpos,s.base]
  obtain ⟨a,b,go⟩ := h.trace
  let e := 8*q+2*d.vs.length
  let t := FarSide.regs N e e (FarSide.parent q) a b
  have stop : step (width q) FarSide.program ⟨8,t⟩ = .halt 1 :=
    step_halt (s := ⟨8,t⟩) (i := 0) rfl
  obtain ⟨z,run,val,mem,_⟩ := Link.native (limit := 26) (by decide : 7+2 ≤ 48) (by decide)
    (by simp [readArgs,Arg.dest]) FarSide.fixed.2.2 ok h.initial reg rfl rfl go stop 25
  rw [Link.ticks,show readArgs.length = 10 from rfl,show 10+2*(8*d.vs.length+1+1)+2 =
    12+2*FarSide.cost d by unfold FarSide.cost; omega] at run
  exact ⟨z,run,mem,val⟩

variable [Fintype V] [DecidableEq V]

def coreCost (d : Indexed.Data V) (k : ℕ) (ok : Bool) :=
  LinkWires.time d + LinkForward.cost d k + 2 +
    if ok then LinkBack.cost d + (12+2*FarSide.cost d) else 0

theorem solve (s : Loc y d q k j) (hv : d.vol ≤ q) (hk : k ≤ 2*q)
    {X Y B C : Mem} {u : ℕ} {ok : Bool} {a : RamFlow.Banks (Cut.Net.Node V) (Cut.Net.Edge d.rel)}
    (x : NetNodes.Built (width q) q (base q) y.mem B key d)
    (v : NetVertex.Written (width q) q (wireBase q) B C key d W S T U k I D)
    (e : NetArc.Written (width q) q (wireBase q+12*d.vs.length) C X key d k)
    (f : NetFlow.Forward q X Y key d (d.net W S T U k I D) k u ok a)
    (rev : if ok then ∃ Z, NetFlow.Backward q Y Z key d (d.net W S T U k I D) a.flow ∧
      FarSide.Written q Z N key d else N = Y) :
    ∃ z t, core.RunsTo (width q) y z t ∧ t ≤ coreCost d k ok ∧ z.mem = N ∧ z.regs 25 = ok.toNat := by
  obtain ⟨m,l,rfl,b⟩ := emit s hv hk x v e
  obtain ⟨u,t,g,le,rfl,a,p,bit⟩ := LinkForward.simulate b hv f
  cases ok with
  | false =>
    have r := (l.seq g).seq (LinkGuard.skip success bit)
    exact ⟨_,_,r,by simp only [coreCost,Bool.false_eq_true,if_false]; omega,
      (show N = u.mem from rev).symm,bit⟩
  | true =>
    obtain ⟨Z,r,w⟩ := rev
    have zero := LinkTables.keep (i := 0) (v := 0) u (by decide)
    have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
    obtain ⟨u',t',run,bound,rfl,a',_⟩ := LinkBack.simulate (LinkForward.same a zero)
      (LinkFlow.Regs.frame p zero) hq _ r
    obtain ⟨z,go,mem,flag⟩ := read_run a' hq w
    have yes : u.regs 25 ≠ 0 := by rw [bit]; decide
    exact ⟨_,_,(l.seq g).seq (LinkGuard.enter yes (run.seq go)),
      by simp only [coreCost,if_true]; omega,mem,flag⟩

end DFVS.Flat.LinkPath
