import DFVS.SCC
import DFVS.Network

/-!
# Consecutive minimum cuts from one residual network

Retain the last integral flow of the bounded augmenting path procedure.
Minimum source sides are precisely the residual-closed source sides.
A reverse topological numbering of the residual SCCs therefore orders the
optional original vertices in blocks. Cutting between successive blocks
gives consecutive projected minima, even when some SCCs only contain gates.
-/

open Finset Relation
open scoped Classical

namespace DFVS.Flow.Network
noncomputable section
universe u
variable {N E : Type u} {g : Network N E} {f : E → ℕ} {x y : N}
  {A : Finset N} {k p : ℕ}

/-- An SCC numbering in reverse topological order. -/
structure Numbering (g : Network N E) (f : E → ℕ) [Fintype N] where
  rank : N → ℕ
  small : ∀ x, rank x < Fintype.card N
  anti : ∀ ⦃x y⦄, g.Can f x y → rank y ≤ rank x
  tied : ∀ ⦃x y⦄, rank x = rank y → g.Can f x y

variable [Fintype N]

/-- Two DFS passes on the residual graph, as proved in SCC. -/
def numbering (g : Network N E) (f : E → ℕ) : Numbering g f where
  rank := SCC.rank (g.Arc f)
  small := SCC.small (g.Arc f)
  anti := fun _ _ h => SCC.anti _ h
  tied := fun _ _ h => SCC.tied _ h

/-- A residual adjacency pair is represented by at least one oriented wire. -/
theorem numbering_visits [Fintype E] (g : Network N E) (f : E → ℕ) :
    SCC.visits (g.Arc f) ≤ 2 * (Fintype.card N + 2 * Fintype.card E) := by
  let wires := (univ : Finset (Bool × E)).image fun d =>
    if d.1 then (g.tail d.2,g.head d.2) else (g.head d.2,g.tail d.2)
  have sub : (univ.filter fun p : N × N => g.Arc f p.1 p.2) ⊆ wires := by
    rintro ⟨x,y⟩ hp
    obtain ⟨e,h⟩ := (mem_filter.mp hp).2
    rcases h with ⟨ha,hb,_⟩|⟨ha,hb,_⟩
    · exact mem_image.mpr ⟨(true,e),mem_univ _,Prod.ext ha hb⟩
    · exact mem_image.mpr ⟨(false,e),mem_univ _,Prod.ext ha hb⟩
  rw [SCC.visits_eq]
  have h : wires.card ≤ 2 * Fintype.card E := by
    unfold wires
    exact card_image_le.trans_eq (by simp)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left ((card_le_card sub).trans h) _)

def Numbering.side (r : g.Numbering f) (i : ℕ) :=
  univ.filter fun x => g.Can f g.src x ∨ (r.rank x < i ∧ ¬g.Can f x g.dst)

@[simp] theorem Numbering.mem_side {r : g.Numbering f} {i : ℕ} :
    x ∈ r.side i ↔ g.Can f g.src x ∨ (r.rank x < i ∧ ¬g.Can f x g.dst) := by
  simp [side]

theorem Numbering.side_src (r : g.Numbering f) (hn : ¬ g.Can f g.src g.dst) (i : ℕ) :
    g.Side (r.side i) :=
  ⟨mem_side.mpr (.inl .refl),fun h => (mem_side.mp h).elim hn fun hh => hh.2 .refl⟩

theorem Numbering.side_closed (r : g.Numbering f) {i : ℕ} (hx : x ∈ r.side i)
    (hp : g.Can f x y) : y ∈ r.side i := by
  rcases mem_side.mp hx with h | ⟨hl,hn⟩
  · exact mem_side.mpr (.inl (h.trans hp))
  exact mem_side.mpr (.inr ⟨(r.anti hp).trans_lt hl,fun h => hn (hp.trans h)⟩)

theorem Numbering.side_mono (r : g.Numbering f) {i j : ℕ} (h : i ≤ j) :
    r.side i ⊆ r.side j := by
  intro u hu
  exact mem_side.mpr ((mem_side.mp hu).imp id fun hs => ⟨hs.1.trans_le h,hs.2⟩)

theorem Numbering.side_jump (r : g.Numbering f) {i : ℕ} (hx : x ∈ r.side (i+1))
    (hn : x ∉ r.side i) : r.rank x = i := by
  rcases mem_side.mp hx with h | ⟨hl,hf⟩
  · exact False.elim (hn (mem_side.mpr (.inl h)))
  have hh : ¬ r.rank x < i := fun h => hn (mem_side.mpr (.inr ⟨h,hf⟩))
  omega

variable [DecidableEq N] [Fintype E]
omit [Fintype N] in
theorem minimum_closed (h : g.Feasible f k) (hs : g.Side A) (hc : g.cut A = k)
    (hx : x ∈ A) (hp : g.Can f x y) : y ∈ A := by
  have hz : g.residual f A = 0 := by rw [h.2 _ hs] at hc; omega
  induction hp with
  | refl => exact hx
  | tail _ ha ih =>
    by_contra hn
    obtain ⟨e,he⟩ := ha
    have hr : g.remaining f A e = 0 := (sum_eq_zero_iff.mp hz) e (mem_univ _)
    rcases he with ⟨rfl,rfl,hc⟩|⟨rfl,rfl,hc⟩ <;> simp [remaining,ih,hn] at hr <;> omega

theorem Numbering.minimum (r : g.Numbering f) (h : g.Feasible f k) (hn : ¬ g.Can f g.src g.dst)
    (i : ℕ) : g.cut (r.side i) = k := by
  rw [h.2 _ (r.side_src hn i)]
  suffices g.residual f (r.side i) = 0 by rw [this,zero_add]
  apply sum_eq_zero
  intro e _
  unfold remaining
  split
  · rename_i hc
    apply Nat.sub_eq_zero_of_le
    by_contra! hlt
    exact hc.2 (r.side_closed hc.1 (.single ⟨e,.inl ⟨rfl,rfl,hlt⟩⟩))
  split
  · rename_i hc
    by_contra! hne
    exact hc.2 (r.side_closed hc.1 (.single ⟨e,.inr ⟨rfl,rfl,Nat.pos_of_ne_zero hne⟩⟩))
  · rfl

theorem Numbering.extremes (r : g.Numbering f) (h : g.Feasible f k)
    (hs : g.Side A) (hc : g.cut A = k) :
    r.side 0 ⊆ A ∧ A ⊆ r.side (Fintype.card N) := by
  constructor
  · intro x hx
    exact minimum_closed h hs hc hs.1 ((mem_side.mp hx).resolve_right (by simp))
  · intro x hx
    exact mem_side.mpr (.inr ⟨r.small _,fun hh => hs.2 (minimum_closed h hs hc hx hh)⟩)

variable [DecidableEq E]

/-- The augmenting path loop of execute retaining its final flow. -/
def lastFlow (g : Network N E) : ℕ → (E → ℕ) → E → ℕ
  | 0, f => f
  | m+1, f => if h : g.Can f g.src g.dst then g.lastFlow m (send h) else f

omit [Fintype N] in
/-- The single-pass loop returns exactly the flow used to define the
residual order, unless the final test can still augment it. -/
theorem capped_last (g : Network N E) (m : ℕ) (f : E → ℕ) :
    (g.capped m f).final =
      if g.Can (g.lastFlow m f) g.src g.dst then none else some (g.lastFlow m f) := by
  induction m generalizing f with
  | zero =>
    rw [capped,lastFlow]
    by_cases h : g.Can f g.src g.dst
    · have hn : (g.augment f).1 ≠ none := fun e => augment_none.mp e h
      cases he : (g.augment f).1 with
      | none => exact False.elim (hn he)
      | some z => simp [h]
    simp [augment_none.mpr h,h]
  | succ m ih =>
    rw [capped,lastFlow]
    by_cases h : g.Can f g.src g.dst
    · rw [dif_pos h]
      cases he : (g.augment f).1 with
      | none => exact False.elim (augment_none.mp he h)
      | some z => simpa only [send,he,Option.getD_some] using ih z
    rw [dif_neg h,if_neg h,augment_none.mpr h]

theorem lastFlow_eq (g : Network N E) (m : ℕ) (f : E → ℕ) :
    (g.execute m f).1 = if g.Can (g.lastFlow m f) g.src g.dst then none
      else some (g.far (g.lastFlow m f)) := by
  induction m generalizing f with
  | zero => rw [execute,lastFlow]
  | succ m ih =>
    rw [execute,lastFlow]
    by_cases h : g.Can f g.src g.dst
    · rw [dif_pos h,dif_pos h]
      exact ih _
    rw [dif_neg h,dif_neg h,if_neg h]

omit [Fintype N] in
theorem lastFlow_spec (h : g.Feasible f k) (m : ℕ)
    (hs : g.Side A) (hc : g.cut A ≤ k + m) :
    ∃ j, g.Feasible (g.lastFlow m f) j ∧ ¬ g.Can (g.lastFlow m f) g.src g.dst := by
  induction m generalizing k f with
  | zero =>
    rw [lastFlow]
    refine ⟨k,h,?_⟩
    intro hp
    obtain ⟨_,_,hw⟩ := path_of_can hp
    have := (h.augment hw).lower hs
    omega
  | succ m ih =>
    rw [lastFlow]
    split
    · rename_i hp
      obtain ⟨_,hw⟩ := send_path hp
      exact ih (h.augment hw) (by omega)
    exact ⟨k,h,by assumption⟩
end
end DFVS.Flow.Network
