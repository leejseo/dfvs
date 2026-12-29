import LinkPathInspect

/-! # Instruction bounds for the three path-controller ports -/
namespace DFVS.Flat.LinkPath
open Indexed (Mask)
open CutControl (queryFee)

variable {V : Type} [DecidableEq V] [Fintype V] {d : Indexed.Data V}

theorem query_paid (hd : d.Valid) (W S T U : Mask V) (p : ℕ) (I D : Mask V)
    (r : CutLoad.Mode) :
    24 + 2*(prepareTime d r + coreCost d p (d.query W S T U p I D).val.isSome) ≤
      20 * queryFee d W S T U p I D r := by
  have pass (k : ℕ) : 3 ≤ FlowSetup.ticks d.nodes.val d.wires.val k :=
    le_trans (by omega : 3 ≤ 4*d.nodes.val.length+2*d.wires.val.length+3)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
  have hx (k : ℕ) : FlowCall.cost d.nodes.val d.wires.val k =
      FlowFee.one d.nodes.val d.wires.val k := rfl
  have := pass p
  have := pass 0
  rw [FarSide.ok_eq hd]
  simp only [coreCost,queryFee,LinkWires.time,LinkForward.cost,LinkBack.cost,
    FarSide.charge,FlowFee.charge,NetBuild.cost,NetNodes.cost,NetVertex.cost,
    NetArc.cost,hx,FlowFee.one_eq]
  split <;> cases r <;> simp only [prepareTime,CutLoad.cost,LinkBanks.copyTime,minusTime] <;> omega

omit [Fintype V] in
theorem inspect_paid (d : Indexed.Data V) (A D : Mask V) :
    24 + 2*(49+2*(CutPath.scan d A D).ram) ≤ 20*(CutPath.scan d A D).ram := by
  simp only [CutPath.scan,CutPath.boundary_eq,CutPick.cost]
  omega

end DFVS.Flat.LinkPath
