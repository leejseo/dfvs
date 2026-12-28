import DFVS.RamDivide
import DFVS.RamSccBounds
import DFVS.RamMedianBounds

/-!
# Dimensions and integer registers during indexed division

Only the graph dimensions, the budget, the clocks and the current
labels and counts occur in the program. In particular the cubic and
exponential time bounds are never loaded into a register.
-/
namespace DFVS.Indexed.Data
open Cut.Net
variable {V : Type} [Fintype V] [DecidableEq V] {d : Data V}
  {k t : ℕ} {S B : Mask V} {v : V}

omit [DecidableEq V] in
/-- Dimension bounds for any of the clocks used by rootPair, labels
and pivot. Here p can be zero for either reachability search. -/
theorem dimensions (d : Data V) {p k : ℕ} (hp : p ≤ k) :
    let n := d.nodes.val.length
    let m := d.wires.val.length
    n ≤ 2*d.vol ∧ m ≤ 4*d.vol ∧ n+1 ≤ 3*d.vol ∧
    2*n+2*m ≤ 12*d.vol ∧ RamFlow.deadline n m p ≤ 60*((k+1)*d.vol) := by
  intro n m
  have hn : n ≤ 2*d.vol := by unfold n; rw [nodes_length,vol]; omega
  have hm : m ≤ 4*d.vol := by unfold m; rw [wires_length,vol]; omega
  have hv : 0 < d.vol := Nat.succ_pos _
  refine ⟨hn,hm,by omega,by omega,?_⟩
  have hn' : 0 < n := by unfold n; rw [nodes_length]; omega
  refine (RamFlow.deadline_le n m p hn').trans ?_
  have he : n+m ≤ 6*d.vol := by omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 10 (show p+1 ≤ k+1 by omega)) he).trans_eq
    (by ring)

/-- The reachable entries to rounds, starting at the chosen pivot.
The continuation in the second constructor is exactly the one used
when neither outer region contains a cycle. -/
inductive Active (d : Data V) (v : V) (k : ℕ) : ℕ → Mask V → Mask V → Prop
  | first : (d.pivot zero).val = some v → k ≠ 0 →
      Active d v k (k+1) (single v) (diff one (single v))
  | retry {t S B p} : Active d v k (t+1) S B →
      (d.rootPair v B k).val = some p →
      (d.regions k S B p.1 p.2).val.1 = none →
      Active d v k t (d.regions k S B p.1 p.2).val.2.1 (d.regions k S B p.1 p.2).val.2.2

theorem Active.counter (h : Active d v k t S B) : t ≤ k+1 := by
  induction h with
  | first => exact le_rfl
  | retry _ _ _ ih => omega

/-- The actual flow and labels passed to the histogram at an active
round. The two mask arguments are table pointers. -/
theorem Active.tables (hd : d.Valid) (h : Active d v k (t+1) S B)
    {u : d.Tables}
    (he : (d.flowTables (diff one B) (single v) zero (single v) k zero zero).val = some u) :
    let g := d.net (diff one B) (single v) zero (single v) k zero zero
    let r := (d.labels g u.1).val
    let n := d.nodes.val.length
    let a := RamMedian.entry n r u.2.1 u.2.2
    t < k+1 ∧ (∀ e, u.1 e ≤ g.cap e ∧ g.cap e ≤ k+1) ∧
    (∀ x, r x < n) ∧ (∀ j ∈ RamMedian.events d a, j ≤ n+1) := by
  intro g r n a
  obtain ⟨⟨μ,_,hf,_⟩,_⟩ :=
    (hd.flowTables_spec (diff one B) (single v) zero (single v) k zero zero).ok u he
  obtain ⟨o,ho⟩ := hd.labels g u.1
  have hn : n = Fintype.card (Node V) := hd.nodes_enum.length
  refine ⟨h.counter,?_,?_,?_⟩
  · intro e
    refine ⟨hf.1 e,?_⟩
    unfold g
    rw [net_eq]
    rcases capacities e (W := read (diff one B)) (S := read (single v))
      (T := read zero) (U := read (single v)) (I := read zero)
      (D := read zero) (p := k) with hl|hl <;> rw [hl]
    omega
  · intro x
    unfold r
    rw [ho,hn]
    exact o.small x
  · unfold a r
    rw [ho,hn]
    exact RamMedian.event_bounds _ _ _ _

theorem split_budget (hd : d.Valid) {r : Division V} (he : (d.split k).val = some r) :
    r.budget ≤ k := by
  have h := (hd.split_spec k).2 r he
  change (r.plan d).budget ≤ k
  exact h.2.2.elim (fun h => h.1.le) (fun h => (Nat.le_succ _).trans h.1.le)

end DFVS.Indexed.Data
