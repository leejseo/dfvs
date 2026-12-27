import DFVS.Boundary

/-!
# Sharp counting of reachable terminal traces (Appendix A)

We use the directed *vertex* boundary, so the proof does not need auxiliary
split vertices. Erasing a boundary vertex means it is free in all subsequent
cuts. Marked terminals are counted separately, as in the network proof.

Instead of constructing two probability spaces, we compare the two branches
pointwise using integer weights. At a state with cut value λ and recorded
marks M, a witness R has residual cost q = c(A ∪ R). The potential q - λ
never increases and drops by at least Δ at each forced expansion. The weight

    2^(p + λ - q) * max(2p - |M| - q, 0)

combines the likelihood ratio and the first moment estimate. The unforced
branch inequalities are multiplied through by 1 + Δ. This proves the same
bound by finite induction, without division or an optional stopping theorem.
-/

open Finset

namespace DFVS.Cut

variable {V : Type*} [Fintype V] [DecidableEq V] (G : V → V → Prop)

omit [Fintype V] in
private theorem erase_lower (U X : Finset V) (v : V) :
    (U ∩ X).card ≤ (U.erase v ∩ X).card + 1 := by
  rw [erase_inter]
  by_cases h : v ∈ U ∩ X
  · exact (card_erase_add_one h).ge
  · rw [erase_eq_of_notMem h]
    omega

theorem erase_mark {D U A : Finset V} {v : V} (hv : v ∈ U ∩ A) :
    cost G D (U.erase v) A + 1 = cost G D U A := by
  rw [cost, cost, erase_inter, Nat.add_assoc, card_erase_add_one hv]

theorem erase_vertex {D U A : Finset V} {v : V} (hv : v ∈ D ∩ boundary G A) :
    cost G (D.erase v) U A + 1 = cost G D U A := by
  rw [cost, cost, erase_inter, Nat.add_right_comm, card_erase_add_one hv]

theorem mark_farthest {D U A : Finset V} {v : V} (ha : Farthest G D U A)
    (hv : v ∈ U ∩ A) : Farthest G D (U.erase v) A := by
  intro X h
  have h1 := erase_mark G (D := D) hv
  have h2 := erase_lower U X v
  have h3 := ha X h
  unfold cost at *
  omega

theorem erase_farthest {D U A : Finset V} {v : V} (ha : Farthest G D U A)
    (hv : v ∈ D ∩ boundary G A) : Farthest G (D.erase v) U A := by
  intro X h
  have h1 := erase_vertex G (U := U) hv
  have h2 := erase_lower D (boundary G X) v
  have h3 := ha X h
  unfold cost at *
  omega

theorem expand_cost {D U A X : Finset V} (ha : Farthest G D U A)
    (hx : A ⊆ X) (R : Finset V) :
    cost G D U (X ∪ R) + cost G D U A ≤ cost G D U (A ∪ R) + cost G D U X := by
  have sub := submodular G D U (A ∪ R) X
  have low := farthest_le G ha (X := (A ∪ R) ∩ X) (subset_inter subset_union_left hx)
  rw [union_right_comm, union_eq_right.mpr hx] at sub
  omega

theorem force_cost {D U A X R : Finset V} {v : V}
    (hx : insert v A ⊆ X)
    (hmin : ∀ Y : Finset V, insert v A ⊆ Y → cost G D U X ≤ cost G D U Y)
    (hv : v ∈ R) :
    cost G D U (X ∪ R) ≤ cost G D U (A ∪ R) := by
  have sub := submodular G D U (A ∪ R) X
  have hi : insert v A ⊆ A ∪ R := insert_subset (mem_union_right _ hv) subset_union_left
  have low := hmin _ (subset_inter hi hx)
  have hax := Subset.trans (subset_insert v A) hx
  rw [union_right_comm, union_eq_right.mpr hax] at sub
  omega

private def weight (p m l q : ℕ) : ℕ :=
  2^(p + l - q) * (2*p - m - q)

private theorem weight_mark {p m l q m' l' q' : ℕ} (hl : l' + 1 = l) (hq : q' + 1 = q)
    (hm : m' ≤ m + 1) : weight p m l q ≤ weight p m' l' q' := by
  unfold weight
  apply Nat.mul_le_mul
  · apply Nat.pow_le_pow_right (by decide)
    omega
  · omega

private theorem weight_force {p m l q x y : ℕ} (hq : q ≤ p + l)
    (hy : y ≤ q) (hl : l ≤ x) :
    (x - l + 1) * weight p m l q ≤ weight p m x y := by
  unfold weight
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul
  · calc
      _ ≤ 2^(x - l) * 2^(p + l - q) :=
        Nat.mul_le_mul_right _ (show x - l + 1 ≤ 2^(x - l) from Nat.lt_two_pow_self)
      _ ≤ _ := by
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        omega
  · omega

private theorem weight_random {p m l q x y e f : ℕ}
    (hy : y + l ≤ q + x) (hl : l ≤ x) (he : e + 1 = l) (hf : f + 1 = q) :
    (x - l + 1) * weight p m l q ≤
      (x - l) * weight p m e f + weight p m x y := by
  let k := 2^(p + l - q)
  have heq : 2^(p + e - f) = k := congrArg (2^·) (by omega)
  have hle : k ≤ 2^(p + x - y) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold weight
  rw [heq]
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _)
  change (x - l + 1) * (k * _) ≤ _
  rw [mul_left_comm _ k, mul_left_comm (x - l) k, ← mul_add]
  apply Nat.mul_le_mul_left
  by_cases h : 2*p ≤ m + q
  · rw [show 2*p - m - q = 0 by omega, mul_zero]
    exact Nat.zero_le _
  · rw [show 2*p - m - f = (2*p - m - q) + 1 by omega, Nat.mul_add, Nat.add_mul]
    simp only [Nat.mul_one, Nat.one_mul]
    omega

private structure Valid (D U A M : Finset V) (p s : ℕ) (B R : Finset V) : Prop where
  size : B.card = s
  marks : B ⊆ M ∪ (R ∩ U)
  live : R ⊆ D
  reach : ∀ X : Finset V, A ⊆ X → ¬ R ⊆ X → ∃ v ∈ R, v ∈ boundary G X
  budget : cost G D U (A ∪ R) ≤ p + cost G D U A

private theorem valid_mark {D U A M B R : Finset V} {p s : ℕ} {v : V}
    (h : Valid G D U A M p s B R) (hv : v ∈ U ∩ A) :
    Valid G D (U.erase v) A (insert v M) p s B R := by
  refine ⟨h.size,?_,h.live,h.reach,?_⟩
  · intro w hw
    rcases mem_union.mp (h.marks hw) with h1 | h2
    · exact mem_union_left _ (mem_insert_of_mem h1)
    by_cases he : w = v
    · exact mem_union_left _ (mem_insert.mpr (.inl he))
    obtain ⟨hr,hu⟩ := mem_inter.mp h2
    exact mem_union_right _ (mem_inter.mpr ⟨hr,mem_erase.mpr ⟨he,hu⟩⟩)
  · have he := erase_mark G (D := D) hv
    have hl := erase_mark G (D := D) (A := A ∪ R) (v := v) (U := U)
      (mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_union_left _ (mem_inter.mp hv).2⟩)
    have hb := h.budget
    omega

theorem boundary_union {D A R : Finset V} {v : V}
    (hv : v ∈ D ∩ boundary G A) (hr : v ∉ R) : v ∈ D ∩ boundary G (A ∪ R) := by
  obtain ⟨hd,h⟩ := mem_inter.mp hv
  obtain ⟨ha,u,hu,hg⟩ := (mem_boundary G).mp h
  exact mem_inter.mpr ⟨hd,(mem_boundary G).mpr
    ⟨fun hh => (mem_union.mp hh).elim ha hr, u,mem_union_left _ hu,hg⟩⟩

private theorem valid_erase {D U A M B R : Finset V} {p s : ℕ} {v : V}
    (h : Valid G D U A M p s B R) (hv : v ∈ D ∩ boundary G A) (hr : v ∉ R) :
    Valid G (D.erase v) U A M p s B R := by
  refine ⟨h.size,h.marks,?_,h.reach,?_⟩
  · intro w hw
    exact mem_erase.mpr ⟨fun he => hr (he ▸ hw),h.live hw⟩
  · have he := erase_vertex G (U := U) hv
    have hl := erase_vertex G (U := U) (boundary_union G hv hr)
    have hb := h.budget
    omega

private theorem valid_expand {D U A M B R X : Finset V} {p s : ℕ}
    (h : Valid G D U A M p s B R) (ha : Farthest G D U A) (hx : A ⊆ X) :
    Valid G D U X M p s B R := by
  refine ⟨h.size,h.marks,h.live,fun Y hy => h.reach Y (Subset.trans hx hy),?_⟩
  have he := expand_cost G ha hx R
  have hb := h.budget
  omega

private noncomputable def mass (D U A M : Finset V) (p : ℕ) (R : Finset V) :=
  weight p M.card (cost G D U A) (cost G D U (A ∪ R))

private theorem mass_mark {D U A M R : Finset V} {p : ℕ} {v : V} (hv : v ∈ U ∩ A) :
    mass G D U A M p R ≤ mass G D (U.erase v) A (insert v M) p R :=
  weight_mark (erase_mark G hv)
    (erase_mark G (mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_union_left _ (mem_inter.mp hv).2⟩))
    (card_insert_le _ _)

private theorem mass_branch {D U A M B R X : Finset V} {p s : ℕ} {v : V}
    (h : Valid G D U A M p s B R) (ha : Farthest G D U A) (hv : v ∈ D ∩ boundary G A)
    (hx : insert v A ⊆ X)
    (hmin : ∀ Y : Finset V, insert v A ⊆ Y → cost G D U X ≤ cost G D U Y) :
    (cost G D U X - cost G D U A + 1) * mass G D U A M p R ≤
      (cost G D U X - cost G D U A) *
        (if v ∉ R then mass G (D.erase v) U A M p R else 0) + mass G D U X M p R := by
  have hax := Subset.trans (subset_insert v A) hx
  have hl := farthest_le G ha hax
  by_cases hr : v ∈ R
  · rw [if_neg (not_not.mpr hr), Nat.mul_zero, Nat.zero_add]
    exact weight_force h.budget (force_cost G hx hmin hr) hl
  rw [if_pos hr]
  exact weight_random (expand_cost G ha hax R) hl
    (erase_vertex G hv) (erase_vertex G (boundary_union G hv hr))

private theorem terminal {D U A M : Finset V} {p s : ℕ} {F : Finset (Finset V)}
    {R : Finset V → Finset V} (hd : ¬ (D ∩ boundary G A).Nonempty) (hu : ¬ (U ∩ A).Nonempty)
    (h : ∀ B ∈ F, Valid G D U A M p s B (R B)) :
    ∑ B ∈ F, mass G D U A M p (R B) ≤ (2*p).choose s * (2^p * (2*p)) := by
  have hend (B : Finset V) (hb : B ∈ F) : R B ⊆ A := by
    by_contra hn
    obtain ⟨v,hv,hv'⟩ := (h B hb).reach A (Subset.refl _) hn
    exact hd ⟨v,mem_inter.mpr ⟨(h B hb).live hv,hv'⟩⟩
  have sub : F ⊆ M.powersetCard s := by
    intro B hb
    refine mem_powersetCard.mpr ⟨?_,(h B hb).size⟩
    intro v hv
    rcases mem_union.mp ((h B hb).marks hv) with h1 | h2
    · exact h1
    have hh := mem_inter.mp h2
    exact False.elim (hu ⟨v,mem_inter.mpr ⟨hh.2,hend B hb hh.1⟩⟩)
  have eq (B : Finset V) (hb : B ∈ F) :
      mass G D U A M p (R B) = 2^p * (2*p - M.card) := by
    simp [mass,weight,cost,union_eq_left.mpr (hend B hb),
      not_nonempty_iff_eq_empty.mp hd,not_nonempty_iff_eq_empty.mp hu]
  rw [sum_congr rfl eq, sum_const, nsmul_eq_mul]
  by_cases hm : M.card ≤ 2*p
  · have hf := card_le_card sub
    rw [card_powersetCard] at hf
    exact Nat.mul_le_mul (hf.trans (Nat.choose_le_choose s hm))
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hm), Nat.mul_zero, Nat.mul_zero]
    exact Nat.zero_le _

/-- Recursing on the two branches, erasure keeps precisely the witnesses
with v outside R. Expansion is possible for every witness. -/
private theorem mass_bound (p s : ℕ) (R : Finset V → Finset V)
    (D U A M : Finset V) (F : Finset (Finset V))
    (ha : Farthest G D U A) (h : ∀ B ∈ F, Valid G D U A M p s B (R B)) :
    ∑ B ∈ F, mass G D U A M p (R B) ≤ (2*p).choose s * (2^p * (2*p)) := by
  by_cases hu : (U ∩ A).Nonempty
  · obtain ⟨v,hv⟩ := hu
    have hdec := card_erase_add_one (mem_inter.mp hv).1
    refine le_trans ?_ (mass_bound p s R D (U.erase v) A (insert v M) F
      (mark_farthest G ha hv) (fun B hb => valid_mark G (h B hb) hv))
    exact sum_le_sum fun _ _ => mass_mark G hv
  by_cases hd : (D ∩ boundary G A).Nonempty
  · obtain ⟨v,hv⟩ := hd
    obtain ⟨X,hx,hfar,hmin⟩ := minSide G D U (insert v A)
    have hav : v ∉ A := ((mem_boundary G).mp (mem_inter.mp hv).2).1
    have hax := Subset.trans (subset_insert v A) hx
    have hlt := card_lt_card (show A ⊂ X from
      ⟨hax, fun h' => hav (h' (hx (mem_insert_self _ _)))⟩)
    have hmax := card_le_univ X
    have hdec := card_erase_add_one (mem_inter.mp hv).1
    have he := mass_bound p s R (D.erase v) U A M (F.filter (fun B => v ∉ R B))
      (erase_farthest G ha hv) (fun B hb => valid_erase G
        (h B (mem_filter.mp hb).1) hv (mem_filter.mp hb).2)
    have hx' := mass_bound p s R D U X M F hfar (fun B hb => valid_expand G (h B hb) ha hax)
    let δ := cost G D U X - cost G D U A
    apply Nat.le_of_mul_le_mul_left (c := δ + 1) _ (Nat.succ_pos _)
    rw [Nat.add_mul δ 1 ((2*p).choose s * _), Nat.one_mul]
    refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left δ he) hx')
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun B hb => mass_branch G (h B hb) ha hv hx hmin
  exact terminal G hd hu h
termination_by D.card + U.card + (Fintype.card V - A.card)
decreasing_by all_goals omega

/-- Theorem 11. Each s-set B may be any subset of the terminals hit by
an internally reachable source side whose vertex boundary and selected
terminal count together cost at most p. -/
theorem trace_bound (S T : Finset V) (p s : ℕ) (F : Finset (Finset V)) (hp : 0 < p)
    (h : ∀ B ∈ F, B.card = s ∧ ∃ R : Finset V, S ⊆ R ∧ B ⊆ R ∩ T ∧
      (boundary G R).card + (T ∩ R).card ≤ p ∧
      (∀ A : Finset V, S ⊆ A → ¬ R ⊆ A → ∃ u ∈ R ∩ A, ∃ v ∈ R, v ∉ A ∧ G u v)) :
    F.card ≤ 2^(p+1) * (2*p).choose s := by
  classical
  obtain ⟨A,ha,hfar,hmin⟩ := minSide G univ T S
  have hw (B : Finset V) : ∃ R : Finset V, B ∈ F →
      Valid G univ T A ∅ p s B R ∧ p ≤ mass G univ T A ∅ p R := by
    by_cases hb : B ∈ F
    · obtain ⟨hs,R,hr,hb',hc,hreach⟩ := h B hb
      have sub := submodular G univ T A R
      have hm := hmin (A ∩ R) (subset_inter ha hr)
      have low : cost G univ T R ≤ p := by simpa [cost] using hc
      have hq : cost G univ T (A ∪ R) ≤ p := by omega
      refine ⟨R,fun _ => ⟨⟨hs,by simpa using hb',subset_univ _,?_,by omega⟩,?_⟩⟩
      · intro X hx hn
        obtain ⟨u,hu,v,hv,hv',he⟩ := hreach X (Subset.trans ha hx) hn
        exact ⟨v,hv,(mem_boundary G).mpr ⟨hv',u,(mem_inter.mp hu).2,he⟩⟩
      · unfold mass weight
        rw [card_empty, Nat.sub_zero]
        calc
          _ = 1 * p := by rw [one_mul]
          _ ≤ _ := Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide)) (by omega)
    exact ⟨∅,fun hh => False.elim (hb hh)⟩
  obtain ⟨R,hR⟩ := Classical.skolem.mp hw
  have hsum := mass_bound G p s R univ T A ∅ F hfar (fun B hb => (hR B hb).1)
  have lower : ∑ _B ∈ F, p ≤ ∑ B ∈ F, mass G univ T A ∅ p (R B) :=
    sum_le_sum fun B hb => (hR B hb).2
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at lower
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = F.card * p := by rw [mul_comm]
    _ ≤ _ := lower.trans hsum
    _ = _ := by rw [pow_succ]; ring


/-! ## A sharper count for one terminal

When the requested trace has size one we can retire a candidate as soon as
its terminal is recorded. The remaining budget for total weight is then
λ · 2^p. This gives the upper bound in the remark after Theorem 11 directly.
-/

private noncomputable def singleMass (D U A : Finset V) (p : ℕ) (R : Finset V) : ℕ :=
  2^(p + cost G D U A - cost G D U (A ∪ R))

private theorem single_branch {D U A R X : Finset V} {p : ℕ} {v t : V}
    (h : Valid G D U A ∅ p 1 {t} R) (ha : Farthest G D U A) (hv : v ∈ D ∩ boundary G A)
    (hx : insert v A ⊆ X)
    (hmin : ∀ Y : Finset V, insert v A ⊆ Y → cost G D U X ≤ cost G D U Y) :
    (cost G D U X - cost G D U A + 1) * singleMass G D U A p R ≤
      (cost G D U X - cost G D U A) *
        (if v ∉ R then singleMass G (D.erase v) U A p R else 0) + singleMass G D U X p R := by
  have hax := Subset.trans (subset_insert v A) hx
  have hl := farthest_le G ha hax
  by_cases hr : v ∈ R
  · rw [if_neg (not_not.mpr hr), Nat.mul_zero, Nat.zero_add]
    have hb := h.budget
    have hf := force_cost G hx hmin hr
    refine le_trans (Nat.mul_le_mul_right _ (show cost G D U X - cost G D U A + 1 ≤
      2^(cost G D U X - cost G D U A) from Nat.lt_two_pow_self)) ?_
    unfold singleMass
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [if_pos hr, Nat.add_mul, Nat.one_mul]
  have hx' := expand_cost G ha hax R
  have he := erase_vertex G (U := U) hv
  have hf := erase_vertex G (U := U) (boundary_union G hv hr)
  unfold singleMass
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem single_mark {D U A R : Finset V} {p : ℕ} {v t : V}
    (h : Valid G D U A ∅ p 1 {t} R) (hv : v ∈ U ∩ A) (hne : t ≠ v) :
    Valid G D (U.erase v) A ∅ p 1 {t} R := by
  have h' := valid_mark G h hv
  refine ⟨h'.size,?_,h'.live,h'.reach,h'.budget⟩
  have hm := h.marks
  simp only [singleton_subset_iff,empty_union,mem_inter,mem_erase] at hm ⊢
  exact ⟨hm.1,hne,hm.2⟩

private theorem single_mark_step {D U A : Finset V} {p : ℕ} {v : V}
    (ha : Farthest G D U A) (hv : v ∈ U ∩ A)
    (F : Finset V) (R : V → Finset V) :
    ∑ t ∈ F, singleMass G D U A p (R t) ≤
      (∑ t ∈ F.erase v, singleMass G D (U.erase v) A p (R t)) + 2^p := by
  have hm (t : V) : singleMass G D U A p (R t) = singleMass G D (U.erase v) A p (R t) := by
    have he := erase_mark G (D := D) hv
    have hf := erase_mark G (D := D) (A := A ∪ R t) (v := v) (U := U)
      (mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_union_left _ (mem_inter.mp hv).2⟩)
    unfold singleMass
    congr 1
    omega
  by_cases hh : v ∈ F
  · rw [← sum_erase_add _ _ hh]
    refine Nat.add_le_add (sum_le_sum fun t _ => (hm t).le) ?_
    have hle := farthest_le G ha (X := A ∪ R v) subset_union_left
    unfold singleMass
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [erase_eq_of_notMem hh]
  exact (sum_le_sum (s := F) fun t _ => (hm t).le).trans (Nat.le_add_right _ _)

private theorem single_bound (p : ℕ) (R : V → Finset V)
    (D U A : Finset V) (F : Finset V)
    (ha : Farthest G D U A) (h : ∀ t ∈ F, Valid G D U A ∅ p 1 {t} (R t)) :
    ∑ t ∈ F, singleMass G D U A p (R t) ≤ cost G D U A * 2^p := by
  by_cases hu : (U ∩ A).Nonempty
  · obtain ⟨v,hv⟩ := hu
    have hdec := card_erase_add_one (mem_inter.mp hv).1
    have hr := single_bound p R D (U.erase v) A (F.erase v)
      (mark_farthest G ha hv) (fun t ht => single_mark G
        (h t (mem_erase.mp ht).2) hv (mem_erase.mp ht).1)
    refine (single_mark_step G ha hv F R).trans ?_
    rw [← erase_mark G (D := D) hv, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right hr _
  by_cases hd : (D ∩ boundary G A).Nonempty
  · obtain ⟨v,hv⟩ := hd
    obtain ⟨X,hx,hfar,hmin⟩ := minSide G D U (insert v A)
    have hav : v ∉ A := ((mem_boundary G).mp (mem_inter.mp hv).2).1
    have hax := Subset.trans (subset_insert v A) hx
    have hlt := card_lt_card (show A ⊂ X from
      ⟨hax, fun h' => hav (h' (hx (mem_insert_self _ _)))⟩)
    have hmax := card_le_univ X
    have hdec := card_erase_add_one (mem_inter.mp hv).1
    have he := single_bound p R (D.erase v) U A (F.filter (fun B => v ∉ R B))
      (erase_farthest G ha hv) (fun B hb => valid_erase G
        (h B (mem_filter.mp hb).1) hv (mem_filter.mp hb).2)
    have hx' := single_bound p R D U X F hfar (fun B hb => valid_expand G (h B hb) ha hax)
    let δ := cost G D U X - cost G D U A
    apply Nat.le_of_mul_le_mul_left (c := δ + 1) _ (Nat.succ_pos _)
    have hel := erase_vertex G (U := U) hv
    have hh := farthest_le G ha hax
    have costEq : (δ + 1) * (cost G D U A * 2^p) =
        δ * (cost G (D.erase v) U A * 2^p) + cost G D U X * 2^p := by
      have hxq : cost G D U X = δ + cost G D U A := (Nat.sub_add_cancel hh).symm
      rw [hxq,← hel]
      ring
    rw [costEq]
    refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left δ he) hx')
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun B hb => single_branch G (h B hb) ha hv hx hmin
  have hf : F = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro t ht
    have ht' := (h t ht).marks
    simp only [singleton_subset_iff,empty_union,mem_inter] at ht'
    by_cases hn : R t ⊆ A
    · exact hu ⟨t,mem_inter.mpr ⟨ht'.2,hn ht'.1⟩⟩
    obtain ⟨v,hv,hv'⟩ := (h t ht).reach A (Subset.refl _) hn
    exact hd ⟨v,mem_inter.mpr ⟨(h t ht).live hv,hv'⟩⟩
  simp [hf]
termination_by D.card + U.card + (Fintype.card V - A.card)
decreasing_by all_goals omega

/-- Exact upper bound from the singleton remark in Appendix A.
Here d + 1 pays for deletions plus the one terminal gate. -/
theorem single_trace_bound (S T : Finset V) (d : ℕ) (F : Finset V)
    (h : ∀ t ∈ F, ∃ R : Finset V, S ⊆ R ∧ t ∈ R ∩ T ∧
      (boundary G R).card + (T ∩ R).card ≤ d+1 ∧
      (∀ A : Finset V, S ⊆ A → ¬ R ⊆ A → ∃ u ∈ R ∩ A, ∃ v ∈ R, v ∉ A ∧ G u v)) :
    F.card ≤ 2^d := by
  classical
  obtain ⟨A,ha,hfar,hmin⟩ := minSide G univ T S
  have hw (t : V) : ∃ R : Finset V, t ∈ F →
      Valid G univ T A ∅ (d+1) 1 {t} R ∧
      2^(cost G univ T A) ≤ singleMass G univ T A (d+1) R := by
    by_cases ht : t ∈ F
    · obtain ⟨R,hr,ht',hc,hreach⟩ := h t ht
      have sub := submodular G univ T A R
      have hm := hmin (A ∩ R) (subset_inter ha hr)
      have low : cost G univ T R ≤ d+1 := by simpa [cost] using hc
      have hq : cost G univ T (A ∪ R) ≤ d+1 := by omega
      refine ⟨R,fun _ => ⟨⟨card_singleton _,by simpa using ht',subset_univ _,?_,by omega⟩,?_⟩⟩
      · intro X hx hn
        obtain ⟨u,hu,v,hv,hv',he⟩ := hreach X (Subset.trans ha hx) hn
        exact ⟨v,hv,(mem_boundary G).mpr ⟨hv',u,(mem_inter.mp hu).2,he⟩⟩
      · unfold singleMass
        exact Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨∅,fun hh => False.elim (ht hh)⟩
  obtain ⟨R,hR⟩ := Classical.skolem.mp hw
  have hsum := single_bound G (d+1) R univ T A F hfar (fun t ht => (hR t ht).1)
  have lower : ∑ _t ∈ F, 2^(cost G univ T A) ≤ ∑ t ∈ F, singleMass G univ T A (d+1) (R t) :=
    sum_le_sum fun t ht => (hR t ht).2
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at lower
  have twice (n : ℕ) : n*2 ≤ 2^n := by
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := cost G univ T A))
  calc
    _ ≤ _ := lower.trans hsum
    _ = 2^d * (cost G univ T A * 2) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (twice _)

end DFVS.Cut
