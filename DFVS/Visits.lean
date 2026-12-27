import DFVS.Accounting
import DFVS.Network

/-! Relating the scan charge to the size of the split networks visited by
the tree. A residual traversal scans every node and both arc orientations.
Work for the two finite filters is bounded via the actual search pool. -/
namespace DFVS
open Finset Cut Cut.Net
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cutVisits (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :=
  let r := smallSides G W S T U p
  let paths := pathSearches G W S T U p (2*p) ∅ ∅
  let size := Fintype.card V + Compression.arcCount G
  let wires := Fintype.card (Edge G)
  let nodes := Fintype.card (Node V)
  (paths + r.calls)*(nodes+2*wires) +
    ((r.family.card+1)^2 + (r.family.card*2^p+1)^2 + (p+2)^2)*size

theorem cutVisits_le [Nonempty V] (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :
    cutVisits G W S T U p ≤ 12 *
      (scans p (smallSides G W S T U p) * (Fintype.card V + Compression.arcCount G)) := by
  let n := Fintype.card V
  let m := Compression.arcCount G
  let r := smallSides G W S T U p
  have hn : 0 < n := Fintype.card_pos
  have he : (edges G).card = m := rfl
  have size : Fintype.card (Node V) + 2*Fintype.card (Edge G) ≤ 12*(n+m) := by
    rw [node_count,edge_count,he]
    change 2*n + 2 + 2*(m + 4*n) ≤ _
    omega
  have paths := pathSearches_le (G := G) (W := W) (S := S) (T := T) (U := U) (p := p)
    (I := ∅) (D := ∅) (2*p)
  rw [search_eq] at paths
  have hc : pathSearches G W S T U p (2*p) ∅ ∅ + r.calls ≤ (r.calls+1)*(p+2) := by
    exact (Nat.add_le_add_right paths r.calls).trans (by
      change r.calls * (p+1) + r.calls ≤ _
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _))
  let other := (r.family.card+1)^2 + (r.family.card*2^p+1)^2 + (p+2)^2
  have hr := Nat.mul_le_mul hc size
  refine (Nat.add_le_add hr (Nat.le_mul_of_pos_left (other*(n+m)) (by decide : 0 < 12))).trans_eq ?_
  change (r.calls+1)*(p+2)*(12*(n+m)) + 12*(other*(n+m)) = 12*(scans p r*(n+m))
  unfold scans other
  ring

theorem family_inputs (G : V → V → Prop) (W S T : Finset V) (s d : ℕ) :
    (∑ R ∈ gateSides G W S T (d+s), ((R ∩ T).powersetCard s).card) ≤
      (smallSides G W S T ∅ (d+s)).family.card * 2^(d+s) := by
  let K := gateSides G W S T (d+s)
  have hc : K.card ≤ (smallSides G W S T ∅ (d+s)).family.card := by
    unfold K
    rw [gateSides_eq_filter]
    exact (card_filter_le _ _).trans card_image_le
  refine (sum_le_card_nsmul _ _ (2^(d+s)) ?_).trans ?_
  · intro R hR
    have h := (mem_gateSides.mp hR).2.1
    rw [price_eq,inter_comm] at h
    rw [card_powersetCard]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [nsmul_eq_mul,Nat.cast_id]
    exact Nat.mul_le_mul_right _ hc

end DFVS
