import DFVS.RamSolveBound
import DFVS.RamInduce
import DFVS.RamRestore

/-! # Recombination after the two recursive calls -/

namespace DFVS.Indexed.Data
open Finset Recursive Compression
variable {V : Type} [Fintype V] [i : DecidableEq V] {d : Data V}
  {k c : ℕ} {f : Data V → Mask V → ℕ → Code (Option (Mask V))}

/-- If a child fails, return failure. Otherwise write the two lifted
masks and their union with the separator before calling restore. -/
def join (d : Data V) (f : Data V → Mask V → ℕ → Code (Option (Mask V)))
    (k : ℕ) (r : Division V) (l : Option (Mask ↥(read r.A)))
    (b : Option (Mask ↥(read r.B))) : Code (Option (Mask V)) :=
  match l,b with
  | some x,some y => do
    let a ← d.promote r.A x
    let b ← d.promote r.B y
    let W ← d.materialize (cup (cup r.S a) b)
    d.restore f W k
  | _,_ => pure none

private theorem restore_pair (hd : d.Valid) {r : Division V} (hg : Good d.graph k (r.plan d))
    {x : Mask ↥(read r.A)} {y : Mask ↥(read r.B)}
    (hx : (d.induce r.A).val.Accept r.budget (some x))
    (hy : (d.induce r.B).val.Accept r.budget (some y)) :
    let W := (d.materialize (cup (cup r.S (d.promote r.A x).val) (d.promote r.B y).val)).val
    FVS d.rel (read W) ∧ (read W).card ≤ 6*(k+1)^2 := by
  have hl := hx.success
  have hr := hy.success
  rw [induce_rel] at hl hr
  dsimp only
  rw [hd.materialize,read_cup,read_cup,hd.promote,hd.promote]
  exact @reassemble d.graph i k (r.plan d) (by exact hg) (read x) (read y) hl hr

theorem Valid.join_spec (hd : d.Valid) (hf : DataDisjoint c f)
    {r : Division V} (hg : Good d.graph k (r.plan d))
    {l : Option (Mask ↥(read r.A))} {b : Option (Mask ↥(read r.B))}
    (hl : (d.induce r.A).val.Accept r.budget l)
    (hb : (d.induce r.B).val.Accept r.budget b) :
    d.Accept k (d.join f k r l b).val ∧ (d.join f k r l b).time ≤ 64*Budget.cost c k d.vol := by
  have hv := Budget.volume c k d.vol
  have hp : 0 < d.vol := Nat.succ_pos _
  cases l with
  | none =>
    have no := hl.impossible
    rw [induce_graph] at no
    exact ⟨reject (fun hy => no (children_yes hg hy).1),show 1 ≤ _ by omega⟩
  | some x =>
    cases b with
    | none =>
      have no := hb.impossible
      rw [induce_graph] at no
      exact ⟨reject (fun hy => no (children_yes hg hy).2),show 1 ≤ _ by omega⟩
    | some y =>
      have hw := restore_pair hd hg hl hb
      obtain ⟨hm,ht⟩ := hd.restore_spec hf hw.1 k
      have hc := ht.trans (Budget.restore c k d.vol _ hw.2)
      have hx := d.promote_time r.A x
      have hy := d.promote_time r.B y
      have hl : d.vs.length < d.vol := Nat.lt_succ_of_le (Nat.le_add_right _ _)
      simp only [join,Code.val_bind,Code.time_bind,time_materialize]
      exact ⟨hm,by omega⟩

end DFVS.Indexed.Data
