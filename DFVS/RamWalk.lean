import DFVS.RamColor
import DFVS.RamTicketHierarchy
import DFVS.Algorithm

/-!
# Running one ticket on the indexed graph

The state is a pair of masks, for deletions and for active vertices.
A call fills in the sparse mask from the ticket's successive subset
indices. The parent keeps its coloring while the children run in order
of decreasing right endpoint.
-/
namespace DFVS.Indexed
open RamTicket Finset
variable {h b : ℕ} {p : Profile h b} (t : Meta p)

def children {A : Type} (i a : ℕ) (sub : ℕ → A → Code A) : ℕ → ℕ → A → Code A
  | 0, _, x => return x
  | m+1, c, x => do
    if a ≤ c then
      let j ← t.pos i c
      let y ← sub j x
      children i a sub m (j-1) y
    else return x

theorem children_val {A : Type} (i a : ℕ) (sub : ℕ → A → Code A) (m c : ℕ) (x : A) :
    (children t i a sub m c x).val = walk p.H p.r i a (fun j y => (sub j y).val) m c x := by
  induction m generalizing c x with
  | zero => rfl
  | succ m ih =>
    rw [children,walk]
    split
    · simp only [Code.val_bind,t.pos_val,ih]
    · rfl

theorem children_time {A : Type} {i a c : ℕ} (sub : ℕ → A → Code A)
    (hi : i ≤ h) (ha : a ∈ starts p.H p.r i) (hc : c ≤ p.H) (u : ℕ)
    (ok : ∀ j ∈ starts p.H p.r i, j ∈ Icc a c →
      stop p.H p.r i j ≤ c ∧ ∀ y, (sub j y).time ≤ (stop p.H p.r i j+1-j)*u)
    (m : ℕ) (x : A) :
    (children t i a sub m c x).time ≤ (c+1-a)*(u+18*(h+1))+1 := by
  have h1 := (mem_starts.mp ha).1
  induction m generalizing c x with
  | zero => simp [children]
  | succ m ih =>
    rw [children]
    split
    case isFalse => simp
    rename_i e
    let j := locate p.H p.r i c
    obtain ⟨hj,hm⟩ := locate_spec (r := p.r) (i := i) (mem_Icc.mpr ⟨h1.trans e,hc⟩)
    obtain ⟨hjc,hend⟩ := mem_Icc.mp hm
    have haj : a ≤ j := le_of_not_gt fun hl => (stop_lt hj ha hl).not_ge (e.trans hend)
    obtain ⟨he,hstep⟩ := ok j hj (mem_Icc.mpr ⟨haj,hjc⟩)
    rw [le_antisymm he hend] at hstep
    change j ≤ c at hjc
    have hrest := ih (c := j-1) (by omega) (by
      intro k hk hkm
      obtain ⟨hak,hkj⟩ := mem_Icc.mp hkm
      exact ⟨Nat.le_sub_one_of_lt (stop_lt hk hj (by omega)),
        (ok k hk (mem_Icc.mpr ⟨hak,by omega⟩)).2⟩) (sub j x).val
    have hpos := t.pos_time i c hi
    have hcost := hstep x
    have hd := Nat.le_mul_of_pos_left (18*(h+1)) (show 0 < c+1-j by omega)
    simp only [Code.time_bind,t.pos_val]
    rw [show c+1-a = c+1-j+(j-1+1-a) by omega,add_mul,mul_add (c+1-j)]
    change (t.pos i c).time + ((sub j x).time +
      (children t i a sub m (j-1) (sub j x).val).time + 1) + 1 ≤ _
    omega

abbrev State (V : Type) := Mask V × Mask V
namespace Data
variable {V : Type} [DecidableEq V] [Fintype V] (d : Data V) (W : Mask V)

def nested (q : p.Masks) : ℕ → Code (Mask V)
  | 0 => return W
  | i+1 => do
    if hi : i < t.L-1 then
      let A ← nested q i
      let k ← t.cnt (i+1)
      d.thin A h k (q ⟨i,mem_range.mpr (by rw [← t.levels_eq]; exact hi)⟩).val
    else return zero

def bottom (q : p.Cuts) (j : ℕ) (L : Mask V) (x : State V) : Code (State V) := do
  if hj : 1 ≤ j ∧ j ≤ p.H then
    let k ← t.del j
    let Z ← d.chooseCut W x.1 L x.2 k (q ⟨j,mem_Icc.mpr hj⟩).val
    let C ← d.materialize (cup x.1 Z)
    let U ← d.materialize (diff x.2 L)
    return (C,U)
  else return x

def divideAt (i a : ℕ) (A L : Mask V) (x : State V) (q : p.Split i a) :
    Code (ℕ → Mask V) := do
  let T ← d.materialize (capM x.2 A)
  let D ← t.budget i a
  let s ← attach (t.width i a)
  let B ← (if a = 1 then pure T else d.traceChoice W x.1 L T h b D s.val q.1.val)
  d.color B a s.val (fun k => q.2 (Fin.cast (s.property.trans (t.width_val i a)) k))

def traverse (q : p.Ticket) : ℕ → ℕ → Mask V → State V → Code (State V)
  | 0, j, L, x => d.bottom t W q.2.1 j L x
  | i+1, a, L, x => do
    if hi : i < t.L then
      let y ← attach (t.start (i+1) a)
      if ha : y.val then
        have hi' : i ∈ range (levels p.H) := mem_range.mpr (t.levels_eq ▸ hi)
        have ha' : a ∈ starts p.H p.r (i+1) :=
          of_decide_eq_true (by rw [← t.start_val,← y.property]; exact ha)
        let A ← d.nested t W q.1 i
        let P ← d.divideAt t W i a A L x (q.2.2 ⟨i,hi'⟩ ⟨a,ha'⟩)
        let c ← t.last (i+1) a
        children t i a (fun j => traverse q i j (P j)) (c+1-a) c x
      else return x
    else return x

def run (q : p.Ticket) : Code (State V) := d.traverse t W q t.L 1 W (zero,W)

end Data
end DFVS.Indexed
