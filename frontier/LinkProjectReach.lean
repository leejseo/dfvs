import LinkProjectBuild

/-! # A linked reachability pass on a stored minimum side -/
namespace DFVS.Flat.LinkProject
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open LinkGate (Addr low high)
open Pivot (base)
open NetBuild (wireBase)
open Induce (Mem)

variable {V : Type} [DecidableEq V] [Fintype V] {d : Indexed.Data V}
  {key : V → ℕ} {S X R : Mask V} {q : ℕ} {y z : Data 48} {N : Mem}

def reach := (((((copy (low 1) (low 0)).seq (copy (high 0) (low 1))).seq
  LinkWires.node).seq wires).seq LinkForward.forward).seq read

theorem reach_good : reach.Good := by
  have node : LinkWires.node.Good := Link.call_good _ _ NetNodes.fixed.2 _ _
  exact (((((copy_good _ _).seq (copy_good _ _)).seq node).seq wires_good).seq
    LinkForward.good).seq read_good

theorem reach_run (s : Loc y d q 0 0) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (r : GateResident.Reach q y.mem N key d S X) :
    ∃ z t, reach.RunsTo (width q) y z t ∧ t ≤ 155+2*(WalkReach.charge d+6*d.vs.length) ∧
      Loc z d q 0 0 ∧ Words (width q) z.mem ∧ z.mem = N := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  obtain ⟨A,B,C,F,P,ok,a,hS,hX,hN,hW,hF,hR⟩ := r
  obtain ⟨u,sendS,sl,sm,rfl⟩ := scatter (s := low 1) (t := low 0) s hv hm
    (by simp [low,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega)
    (by simpa only [low,Addr.atQ,Bool.false_eq_true,if_false,Nat.zero_add,Nat.zero_mul,Nat.one_mul] using hS)
  obtain ⟨v,sendX,xl,_,rfl⟩ := scatter (s := high 0) (t := low 1) sl hv sm
    (by simp [high,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega)
    (by simpa [low,high,Addr.atQ] using hX)
  obtain ⟨m,nodes,nl,rfl,lim⟩ := LinkWires.node_run xl hq hN
  obtain ⟨x,wire,wl,rfl,reg,last⟩ := wire_run nl hq hW
  have i : x.regs 24 = base q+2*d.nodes.val.length := by
    rw [reg,lim,Indexed.Data.nodes_length]; omega
  have j : x.regs 25 = wireBase q+3*d.wires.val.length := by
    rw [last,Indexed.Data.wires_length]; omega
  obtain ⟨f,t,flow,le,rfl,fl,_⟩ := simulate wl hv hW.words i j hF
  obtain ⟨z,mark,loc,endp⟩ := read_run fl hq hR
  refine ⟨z,_,((((sendS.seq sendX).seq nodes).seq wire).seq flow).seq mark,?_,loc,
    endp.symm ▸ hR.words,endp⟩
  unfold LinkForward.cost at le
  unfold WalkReach.charge WalkBuild.cost copyTime Publish.cost
  omega

end DFVS.Flat.LinkProject
