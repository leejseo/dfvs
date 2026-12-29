import DFVS.RamRecSafe

/-!
# Live data at recursive control boundaries

Count one record for each graph, one for each vertex or arc in it,
and one entry for each mask position. No sharing between levels is
needed for this estimate. The estimate concerns data reachable from
the controller, separately from storage internal to a primitive.
-/
namespace DFVS.Indexed.RecControl
variable {R V : Type} {M : ℕ}

theorem Task.child_vol (t : Task V) (X : Mask V) (k : ℕ) :
    (t.child X k).d.vol ≤ t.d.vol := by
  let _ := t.ty
  change (t.induce X).val.val.vol ≤ t.d.vol
  rw [Task.induce,(Code.certify_spec _ _ _).1]
  simp only [Data.induce,Code.val_bind,Code.val_pure,Code.val_keepMap,Data.vol]
  exact Nat.succ_le_succ
    (Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _))

def Parent.width (p : Parent V) (X : Mask V) := (@read V p.task.ty X).card
def Parent.cells (p : Parent V) := p.task.d.vol + 3*p.task.d.vs.length

theorem Parent.width_le (p : Parent V) (X : Mask V) : p.width X ≤ p.task.d.vs.length := by
  let _ := p.task.ty
  exact (Finset.card_le_univ (read X)).trans_eq p.task.hd.verts.length.symm

theorem Parent.cells_le (p : Parent V) : p.cells ≤ 4*p.task.d.vol := by
  unfold cells Data.vol
  omega

/-- Cardinality of the current answer's vertex type at the given stack. -/
def Stack.width (root : ℕ) : {V : Type} → Stack R V → ℕ
  | _, .base => root
  | _, .left p _ _ => p.width p.plan.A
  | _, .right p _ _ => p.width p.plan.B

def Stack.cells : {V : Type} → Stack R V → ℕ
  | _, .base => 0
  | _, .left p b s => s.cells + p.cells + b.d.vol
  | _, .right p a s => s.cells + p.cells + if a.isSome then p.width p.plan.A else 0

def Machine.cells (root : ℕ) : Machine R → ℕ
  | .enter t s => s.cells + t.d.vol
  | .ret x s => s.cells + if x.isSome then s.width root else 0
  | .done x => if x.isSome then root else 0

def Stack.Fits (M : ℕ) : {V : Type} → Stack R V → Prop
  | _, .base => True
  | _, .left p b s => p.task.d.vol ≤ M ∧ b.d.vol ≤ M ∧ s.Fits M
  | _, .right p _ s => p.task.d.vol ≤ M ∧ s.Fits M

def Machine.Fits (M : ℕ) : Machine R → Prop
  | .enter t s => t.d.vol ≤ M ∧ s.Fits M
  | .ret _ s => s.Fits M
  | .done _ => True

theorem Machine.Fits.advance {m : Machine R} (h : m.Fits M) : (tick m).Fits M := by
  cases m with
  | done => trivial
  | enter t s =>
    obtain ⟨ht,hs⟩ := h
    rw [tick]
    cases he : branch t with
    | leaf => exact hs
    | fork p a b =>
      unfold branch at he
      split at he
      · contradiction
      split at he
      · contradiction
      split at he
      · contradiction
      cases he
      exact ⟨(t.child_vol _ _).trans ht,ht,(t.child_vol _ _).trans ht,hs⟩
  | ret x s =>
    cases s with
    | base => trivial
    | left p b s =>
      obtain ⟨hp,hb,hs⟩ := h
      exact ⟨hb,hp,hs⟩
    | right p a s => exact h.2

theorem Stack.Fits.width {s : Stack R V} (h : s.Fits M) {root : ℕ} (hr : root ≤ M) :
    s.width root ≤ M := by
  cases s with
  | base => exact hr
  | left p b s | right p b s =>
    have hx : p.task.d.vol ≤ M := h.1
    exact (p.width_le _).trans ((Nat.le_succ_of_le (Nat.le_add_right _ _)).trans hx)

theorem Stack.Fits.bound {s : Stack R V} (h : s.Fits M) : s.cells ≤ s.height * (5*M) := by
  induction s with
  | base => simp [cells,height]
  | left p b s ih =>
    obtain ⟨hp,hb,hs⟩ := h
    have hi := ih hs
    have := p.cells_le
    rw [cells,height,Nat.succ_mul]
    omega
  | right p a s ih =>
    obtain ⟨hp,hs⟩ := h
    have hi := ih hs
    have hc := p.cells_le
    have hw := p.width_le p.plan.A
    unfold Data.vol at hp hc
    rw [cells,height,Nat.succ_mul]
    split <;> omega

theorem Machine.Fits.bound {m : Machine R} (h : m.Fits M) {root : ℕ} (hr : root ≤ M) :
    m.cells root ≤ m.height * (5*M) + M := by
  cases m with
  | enter t s => exact Nat.add_le_add h.2.bound h.1
  | ret x s =>
    change s.Fits M at h
    rw [cells,height]
    exact Nat.add_le_add h.bound (by split; exact h.width hr; exact Nat.zero_le _)
  | done x =>
    rw [cells,height,Nat.zero_mul,Nat.zero_add]
    split <;> omega

theorem fits (t : Task R) (i : ℕ) : (tick^[i] (start t)).Fits t.d.vol := by
  induction i with
  | zero => exact ⟨le_rfl,trivial⟩
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.advance

theorem resident (t : Task R) (i : ℕ) :
    (tick^[i] (start t)).cells t.d.vs.length ≤ t.fuel * (5*t.d.vol) + t.d.vol := by
  have hr : t.d.vs.length ≤ t.d.vol := Nat.le_succ_of_le (Nat.le_add_right _ _)
  exact ((fits t i).bound hr).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ (height_bound t i)) le_rfl)

end DFVS.Indexed.RecControl
