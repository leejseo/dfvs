import DFVS.Decompose
import DFVS.SelectionCost

/-!
# Instrumented local decomposition

We follow the same branches as descend, accumulating graph visits. The first
scan tests acyclicity and finds a pivot. At each subsequent stage the root
test and selection share a capped flow. A negative root test omits the SCC
and histogram passes. A successful test charges the boundary and partition
scans plus the sizes of just the induced graphs tested by regionPlan.
-/

namespace DFVS.Recursive
open Finset Cut Cut.Net Flow.Network
open scoped Classical
noncomputable section
universe u
variable {q : Graph.{u}} {v : q.V} {S B R Y : Finset q.V} {k t : ℕ}

/-- The same choice of SCC numbering as residualSelect. -/
def residualOrder (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) : Order q v B k :=
  numbering (rootNet q v B k) (finalFlow q v B k)

theorem residualOrder_eq (μ : ℕ) :
    (residualOrder q v B k).pick = residualSelect q v B k μ := rfl

/-- Eight input scans for forming boundaries, marking the four regions,
building their induced graphs and updating the two maintained sets. The
acyclicity tests are charged only when encountered. -/
def regionVisits (q : Graph) (B R Y : Finset q.V) : ℕ :=
  let K := boundary q.G R ∪ boundary q.G Y
  let L := (B ∩ R) \ K
  let D := (B \ Y) \ K
  8*q.size + 3 * ((q.induce L).size +
    if ¬ FVS (q.induce L).G ∅ then (q.induce ((B \ R) \ K)).size
    else (q.induce D).size +
      if ¬ FVS (q.induce D).G ∅ then (q.induce ((B ∩ Y) \ K)).size else 0)

theorem regionVisits_le (q : Graph) (B R Y : Finset q.V) :
    regionVisits q B R Y ≤ 17*q.size := by
  have hi (A : Finset q.V) : (q.induce A).size ≤ q.size :=
    (induce_mono q (subset_univ A)).trans_eq (induce_univ q)
  unfold regionVisits
  dsimp only
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left 3
    (Nat.add_le_add (hi _) (show _ ≤ 2*q.size from ?_))) _).trans (by omega)
  split
  · exact (hi _).trans (by omega)
  · refine (Nat.add_le_add (hi _) (show _ ≤ q.size from ?_)).trans (by omega)
    split
    · exact hi _
    · exact Nat.zero_le _

/-- One capped flow and its network construction. Construction is charged
eight scans since the network has 2n+2 nodes and m+4n wires with n ≥ 1. -/
def failedVisits (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) :=
  8*q.size + (rootNet q v B k).calls k *
    (Fintype.card (Node q.V) + 2*Fintype.card (Edge q.G))

def stageVisits (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) (R Y : Finset q.V) :=
  8*q.size + selectionVisits (residualOrder q v B k) + regionVisits q B R Y

theorem failedVisits_le (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) (R Y : Finset q.V) :
    failedVisits q v B k ≤ stageVisits q v B k R Y := by
  unfold failedVisits stageVisits selectionVisits
  dsimp only
  have h := Nat.mul_le_mul_right
    (Fintype.card (Node q.V) + 2*Fintype.card (Edge q.G))
    (Nat.le_add_right ((rootNet q v B k).calls k) 4)
  omega

theorem stageVisits_le (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) (R Y : Finset q.V) :
    stageVisits q v B k R Y ≤ 105*(k+1)*q.size := by
  have hs := selectionVisits_le (residualOrder q v B k)
  have hr := regionVisits_le q B R Y
  have hq : q.size ≤ (k+1)*q.size := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold stageVisits
  rw [mul_assoc] at hs ⊢
  omega

theorem networkSize_le (q : Graph) (v : q.V) :
    Fintype.card (Node q.V) + Fintype.card (Edge q.G) ≤ 8*q.size := by
  have hn : 0 < Fintype.card q.V := Fintype.card_pos_iff.mpr ⟨v⟩
  have he : (edges q.G).card = Compression.arcCount q.G := rfl
  rw [node_count,edge_count,he,Graph.size]
  omega

def retainedRoot (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) :=
  let g := rootNet q v B k
  let f := finalFlow q v B k
  if g.Can f g.src g.dst then none else some (decode (g.far f))

theorem retainedRoot_eq : retainedRoot q v B k = rootQuery q v B k :=
  rootQuery_final.symm

def meteredDescend (q : Graph) (v : q.V) (k : ℕ) :
    ℕ → Finset q.V → Finset q.V → Plan q × ℕ
  | 0, S, B => (shrink q k S B,0)
  | t+1, S, B =>
    match retainedRoot q v B k with
    | none => (shrink q k S B,failedVisits q v B k)
    | some _ =>
      let pair := (residualOrder q v B k).pick
      let R := pair.1
      let Y := pair.2
      let cost := stageVisits q v B k R Y
      match regionPlan q k S B R Y with
      | some plan => (plan,cost)
      | none =>
        let next := meteredDescend q v k t (extend q S R Y) (gap q B R Y)
        (next.1,cost+next.2)

theorem meteredDescend_spec (q : Graph) (v : q.V) (k t : ℕ) (S B : Finset q.V) :
    (meteredDescend q v k t S B).1 = (descend residualSelect q v k t S B).1 ∧
      (meteredDescend q v k t S B).2 ≤
        (descend residualSelect q v k t S B).2 * (105*(k+1)*q.size) := by
  induction t generalizing S B with
  | zero => simp [meteredDescend,descend]
  | succ t ih =>
    rw [meteredDescend,descend,retainedRoot_eq]
    cases h : rootQuery q v B k with
    | none =>
      simp only [one_mul,true_and]
      exact (failedVisits_le q v B k ∅ ∅).trans (stageVisits_le _ _ _ _ _ _)
    | some M =>
      let P := residualSelect q v B k (boundary q.G M).card
      rw [residualOrder_eq (boundary q.G M).card]
      have hu := stageVisits_le q v B k P.1 P.2
      cases hp : regionPlan q k S B P.1 P.2 with
      | some plan =>
        dsimp only [P] at hp
        simp only [hp,one_mul,true_and]
        exact hu
      | none =>
        obtain ⟨he,hl⟩ := ih (extend q S P.1 P.2) (gap q B P.1 P.2)
        dsimp only [P] at hp
        simp only [hp,Nat.add_mul,one_mul]
        exact ⟨he,(Nat.add_le_add hu hl).trans_eq (Nat.add_comm _ _)⟩

/-- Initial cycle and pivot scan, followed by exactly the rounds taken. -/
def meteredSplit (q : Graph) (k : ℕ) : Option (Plan q) × ℕ :=
  if h : (Cycle.cyclic q.G ∅).Nonempty then
    if k = 0 then (none,3*q.size)
    else
      let r := meteredDescend q (Cycle.pivot h) k (k+1) {(Cycle.pivot h)} (univ \ {(Cycle.pivot h)})
      (some r.1,3*q.size+r.2)
  else (some ⟨∅,∅,∅,k⟩,3*q.size)

def splitCost (q : Graph) (k : ℕ) := (meteredSplit q k).2

theorem meteredSplit_out (q : Graph) (k : ℕ) :
    (meteredSplit q k).1 = splitWith residualSelect q k := by
  unfold meteredSplit splitWith
  split
  · rename_i h
    split
    · rfl
    · exact congrArg some (meteredDescend_spec q (Cycle.pivot h) k (k+1) {(Cycle.pivot h)}
        (univ \ {(Cycle.pivot h)})).1
  · rfl

theorem splitCost_le (q : Graph) (k : ℕ) : splitCost q k ≤ 128 * fee k q.size := by
  have hs : q.size ≤ fee k q.size := Nat.le_mul_of_pos_left _
    (Nat.pow_pos (Nat.succ_pos _))
  unfold splitCost meteredSplit
  split
  · rename_i h
    split
    · dsimp only
      omega
    · rename_i hk
      let v := (Cycle.pivot h)
      have hm := (meteredDescend_spec q v k (k+1) {v} (univ \ {v})).2
      have hr := (descend_spec residualBalanced (Nat.pos_of_ne_zero hk)
        (Cycle.pivot_spec h) (start_stage q v k)).2
      have hu : (meteredDescend q v k (k+1) {v} (univ \ {v})).2 ≤ 105 * fee k q.size := by
        refine (hm.trans (Nat.mul_le_mul_right _ hr)).trans ?_
        have hq : (k+1)*((k+1)*q.size) ≤ fee k q.size := by
          rw [← mul_assoc,← sq]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
        refine le_trans ?_ (Nat.mul_le_mul_left 105 hq)
        exact le_of_eq (by ring)
      change 3*q.size + (meteredDescend q v k (k+1) {v} (univ \ {v})).2 ≤ _
      omega
  · dsimp only
    omega

theorem meteredSplit_spec (q : Graph) (k : ℕ) :
    meteredSplit q k = (splitWith residualSelect q k,splitCost q k) :=
  Prod.ext (meteredSplit_out q k) rfl

end
end DFVS.Recursive
