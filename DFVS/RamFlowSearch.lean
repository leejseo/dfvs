import DFVS.RamFlowBuild
import DFVS.RamFlowPath

/-!
# Correctness and transition count of the linked residual search

At each instant every enabled dart leaving the marked set is pending.
The potential sums pending entries and pending row pointers with all
entries and one pointer per as yet unmarked row. It decreases by one
even when a discovery pushes a long row.
-/
namespace DFVS.RamFlow
open Flow Finset Function
universe u
variable {N E : Type u} [DecidableEq N]
  {g : Network N E} {f : E → ℕ} {b : Parent N E} {r : Rows N E}
  {d : Dart E} {L : List (Dart E)} {T : Pending E} {m : ℕ}

structure Good (g : Network N E) (f : E → ℕ) (b : Parent N E) (T : Pending E) : Prop where
  source : b g.src ≠ none
  trail : ∀ v, b v ≠ none → ∃ A, Trail g f b v A
  origin_marked : ∀ d ∈ T.flatten, b (origin g d) ≠ none
  pending : ∀ d, b (origin g d) ≠ none → usable g f d = true →
    b (target g d) = none → d ∈ T.flatten

theorem Good.complete (h : Good g f b []) : Marks g f b := by
  intro v
  rw [Option.isSome_iff_ne_none]
  constructor
  · intro hv
    obtain ⟨_,ht⟩ := h.trail v hv
    exact ht.can
  intro hv
  induction hv with
  | refl => exact h.source
  | tail _ ha ih =>
    obtain ⟨d,rfl,rfl,hu⟩ := arc_iff.mp ha
    intro he
    exact List.not_mem_nil (h.pending d ih hu he)

theorem Good.pop (h : Good g f b ([] :: T)) : Good g f b T :=
  ⟨h.source,h.trail,h.origin_marked,h.pending⟩

private theorem tail_mem (x : Dart E) :
    x ∈ ((d :: L) :: T).flatten ↔ x = d ∨ x ∈ (L :: T).flatten := by
  simp only [List.flatten_cons,List.cons_append,List.mem_cons]

theorem Good.skip (h : Good g f b ((d :: L) :: T))
    (hd : ¬ (usable g f d = true ∧ b (target g d) = none)) :
    Good g f b (L :: T) := by
  refine ⟨h.source,h.trail,fun e he => h.origin_marked e ((tail_mem _).mpr (.inr he)),?_⟩
  intro e ho hu he
  exact ((tail_mem _).mp (h.pending e ho hu he)).resolve_left (by
    rintro rfl
    exact hd ⟨hu,he⟩)

variable [Fintype N]

omit [Fintype N] in
private theorem root_iff (g : Network N E) (v : N) : root g v ≠ none ↔ v = g.src := by
  by_cases h : v = g.src <;> simp [root,h]

theorem Indexed.good (hr : Indexed g r m) (f : E → ℕ) : Good g f (root g) [r g.src] := by
  refine ⟨(root_iff ..).mpr rfl,?_,?_,?_⟩
  · intro v hv
    rw [(root_iff ..).mp hv]
    exact ⟨_,.root (by simp [root])⟩
  · intro e he
    simpa [root_iff,hr.mem] using he
  intro e he _ _
  simpa [root_iff,hr.mem] using he

theorem Good.push (h : Good g f b ((d :: L) :: T)) (hr : Indexed g r m)
    (hu : usable g f d = true) (hn : b (target g d) = none) :
    Good g f (update b (target g d) (some (some d))) (r (target g d) :: L :: T) := by
  let c := update b (target g d) (some (some d))
  have keep (v : N) (hv : b v ≠ none) : c v = b v :=
    update_of_ne (by intro he; exact hv (he.symm ▸ hn)) _ _
  have old (v : N) (hv : b v ≠ none) : c v ≠ none := (keep v hv).symm ▸ hv
  have new : c (target g d) ≠ none := by simp [c]
  refine ⟨old _ h.source,?_,?_,?_⟩
  · intro v hv
    by_cases he : v = target g d
    · subst v
      obtain ⟨A,hA⟩ := h.trail _ (h.origin_marked d ((tail_mem _).mpr (.inl rfl)))
      have hf : target g d ∉ A := fun hm => hA.marked _ hm hn
      exact ⟨_,.next d (hA.keep keep) hf hu (update_self ..)⟩
    rw [update_of_ne he] at hv
    obtain ⟨A,hA⟩ := h.trail v hv
    exact ⟨A,hA.keep keep⟩
  · intro e he
    rw [List.flatten_cons,List.mem_append,hr.mem] at he
    rcases he with he | he
    · rw [he]; exact new
    exact old _ (h.origin_marked e ((tail_mem _).mpr (.inr he)))
  intro e ho ha he
  rw [List.flatten_cons,List.mem_append,hr.mem]
  by_cases h₁ : origin g e = target g d
  · exact .inl h₁
  rw [update_of_ne h₁] at ho
  have h₂ : b (target g e) = none := by
    by_contra hne
    exact old _ hne he
  refine .inr (((tail_mem _).mp (h.pending e ho ha h₂)).resolve_left ?_)
  rintro rfl
  exact new he

private def unseen (r : Rows N E) (b : Parent N E) :=
  ∑ v, if (b v).isNone then (r v).length + 1 else 0

private def potential (r : Rows N E) (b : Parent N E) (T : Pending E) :=
  T.flatten.length + T.length + unseen r b

private theorem transfer (r : Rows N E) (v : N) (a : Option (Dart E)) (hb : b v = none) :
    unseen r (update b v (some a)) + ((r v).length + 1) = unseen r b := by
  let cost (c : Parent N E) (u : N) := if (c u).isNone then (r u).length+1 else 0
  change (∑ u, cost (update b v (some a)) u) + _ = ∑ u, cost b u
  have he : ∀ u ∈ univ.erase v, cost (update b v (some a)) u = cost b u := by
    intro u hu
    simp only [cost,update_of_ne (mem_erase.mp hu).1]
  rw [← sum_erase_add _ _ (mem_univ v),← sum_erase_add _ (cost b) (mem_univ v),
      sum_congr rfl he]
  simp [cost,hb]

private theorem initial_potential (hr : Indexed g r m) :
    potential r (root g) [r g.src] = Fintype.card N + 2*m := by
  have he : unseen r (fun _ => none) = 2*m + Fintype.card N := by
    simp [unseen,sum_add_distrib,hr.total]
  have ht := transfer (b := fun _ => none) r g.src none rfl
  rw [he] at ht
  simp only [potential,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_cons,
    List.length_nil,root]
  omega

variable [DecidableEq E] {vs : List N} {es : List E}

private theorem scan_steps (hr : Indexed g r m) (vs : List N) (es : List E)
    (start : E → ℕ) (p k : ℕ) (h : Good g f b T) (hk : potential r b T ≤ k) :
    ∃ c, Good g f c [] ∧
      Within g vs es start (p,.scan T,⟨r,f,b⟩) (p,.scan [],⟨r,f,c⟩) k := by
  induction k generalizing T b with
  | zero =>
    cases T with
    | nil => exact ⟨b,h,.refl _⟩
    | cons => simp only [potential,List.length_cons] at hk; omega
  | succ k ih =>
    cases T with
    | nil => exact ⟨b,h,(Within.refl _).mono (Nat.zero_le _)⟩
    | cons L T =>
      cases L with
      | nil =>
        have hk' : potential r b T ≤ k := by
          simp only [potential,List.flatten_cons,List.nil_append,List.length_cons] at hk ⊢
          omega
        obtain ⟨c,hc,ht⟩ := ih h.pop hk'
        exact ⟨c,hc,.tick ht⟩
      | cons d L =>
        by_cases hu : usable g f d = true ∧ b (target g d) = none
        · have hk' : potential r (update b (target g d) (some (some d)))
              (r (target g d) :: L :: T) ≤ k := by
            have ht := transfer r (target g d) (some d) hu.2
            simp only [potential,List.flatten_cons,List.length_append,List.length_cons] at hk ⊢
            omega
          obtain ⟨c,hc,ht⟩ := ih (h.push hr hu.1 hu.2) hk'
          refine ⟨c,hc,.tick ?_⟩
          simpa only [step,Bool.and_eq_true,Option.isNone_iff_eq_none,if_pos hu] using ht
        have hk' : potential r b (L :: T) ≤ k := by
          simp only [potential,List.flatten_cons,List.length_append,List.length_cons] at hk ⊢
          omega
        obtain ⟨c,hc,ht⟩ := ih (h.skip hu) hk'
        refine ⟨c,hc,.tick ?_⟩
        simpa only [step,Bool.and_eq_true,Option.isNone_iff_eq_none,if_neg hu] using ht

/-- Includes mark clearing on an arbitrary previous parent table. -/
theorem search_steps (hv : Enum vs) (hr : Indexed g r es.length) (start f : E → ℕ)
    (p : ℕ) (b : Parent N E) :
    ∃ c, Good g f c [] ∧
      Within g vs es start (p,.clear vs,⟨r,f,b⟩) (p,.scan [],⟨r,f,c⟩)
        (2*vs.length + 2*es.length + 1) := by
  have hs := init_search g hv es start p ⟨r,f,b⟩
  obtain ⟨c,hc,ht⟩ := scan_steps hr vs es start p _ (hr.good f) (initial_potential hr).le
  exact ⟨c,hc,(hs.trans ht).mono (by rw [hv.length]; omega)⟩

end DFVS.RamFlow
