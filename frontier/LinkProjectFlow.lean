import LinkProjectCopy

/-! # The reachability network uses the same linked forward scan -/
namespace DFVS.Flat.LinkProject
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open Pivot (base)
open NetBuild (wireBase)
open Induce (Mem)
open LinkForward (startArgs Positioned forward)

variable {V : Type} [Fintype V] {d : Indexed.Data V} {key : V → ℕ} {S X : Mask V}
  {q k j : ℕ} {y z : Data 48} {N : Mem}

set_option maxHeartbeats 750000 in
theorem setup (s : Loc y d q k j) (hv : d.vol ≤ q)
    (nodeEnd : y.regs 24 = base q+2*d.nodes.val.length)
    (wireEnd : y.regs 25 = wireBase q+3*d.wires.val.length) :
    (Segment.assignments startArgs).RunsTo (width q) y (Arg.eval y startArgs) 20 ∧
    Loc (Arg.eval y startArgs) d q k j ∧ Positioned (Arg.eval y startArgs) d q k := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := NetMasks.room hq
  have nb : d.wires.val.length ≤ 4*q := by
    rw [Indexed.Data.wires_length]
    unfold Indexed.Data.vol at hv
    omega
  have ok : Arg.Safe (width q) y startArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,startArgs,Function.update,s.volume,
      s.base,s.wire,wireEnd]
    unfold base
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  refine ⟨Segment.assign ok,⟨s.budget,s.volume,s.diag,s.size,s.endpos,
    s.arcpos,s.exponent,s.ctrl,s.base,s.wire,s.rounds⟩,
    ⟨s.base,nodeEnd,wireEnd,?_,?_,?_,?_,?_,s.wire,s.budget,?_,?_⟩⟩
  all_goals simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,startArgs,Function.update,s.volume,
    s.base,s.wire,wireEnd] <;> omega

theorem simulate [DecidableEq V] (s : Loc y d q 0 j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (nodeEnd : y.regs 24 = base q+2*d.nodes.val.length)
    (wireEnd : y.regs 25 = wireBase q+3*d.wires.val.length)
    {a : RamFlow.Banks (Cut.Net.Node V) (Cut.Net.Edge d.rel)} {u : ℕ} {ok : Bool}
    (f : NetFlow.Forward q y.mem N key d (d.walkNet S X) 0 u ok a) :
    ∃ z t, forward.RunsTo (width q) y z t ∧ t ≤ LinkForward.cost d 0 ∧
      z.mem = N ∧ Loc z d q 0 j ∧ Positioned z d q 0 ∧ z.regs 25 = ok.toNat := by
  obtain ⟨A,h,r⟩ := f.calls
  obtain ⟨first,a1,s1⟩ := setup s hv nodeEnd wireEnd
  obtain ⟨b,second,hb,fr⟩ := LinkForward.wipe_run s1 hv hm h
  subst A
  have s2 : Positioned b d q 0 := LinkFlow.Regs.frame s1 fr
  obtain ⟨z,t,last,le,mem,g,v⟩ := LinkFlow.simulate (g := d.walkNet S X)
    (key := NetNodes.key q key) s2 r
  refine ⟨z,_,(first.seq second).seq last,?_,mem,LinkForward.same a1 (fr.trans g),LinkFlow.Regs.frame s2 g,v⟩
  unfold LinkForward.cost
  omega

end DFVS.Flat.LinkProject
