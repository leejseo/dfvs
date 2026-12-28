import DFVS.RamFlowMachine

/-!
# Parent chains and unit augmentation

Each reachable vertex has a simple chain of recorded darts from the source.
This proof invariant is indexed by the vertex set of the chain. Only the
parents are stored by the machine. Rewinding the chain and applying its
updates takes at most two elementary steps per vertex of the chain.
-/
namespace DFVS.RamFlow
open Flow Finset Function
universe u
variable {N E : Type u} {g : Network N E} {f : E → ℕ}
  {x y : N} {u v : Parent N E} {A : Finset N}

theorem arc_iff : g.Arc f x y ↔
    ∃ d, origin g d = x ∧ target g d = y ∧ usable g f d = true := by
  constructor
  · rintro ⟨e,h|h⟩
    · exact ⟨(true,e),h.1,h.2.1,decide_eq_true h.2.2⟩
    · exact ⟨(false,e),h.1,h.2.1,decide_eq_true h.2.2⟩
  · rintro ⟨⟨_|_,e⟩,ho,ht,hu⟩
    · exact ⟨e,Or.inr ⟨ho,ht,of_decide_eq_true hu⟩⟩
    · exact ⟨e,Or.inl ⟨ho,ht,of_decide_eq_true hu⟩⟩

variable [DecidableEq N]

inductive Trail (g : Network N E) (f : E → ℕ) (b : Parent N E) : N → Finset N → Prop
  | root (h : b g.src = some none) : Trail g f b g.src {g.src}
  | next {A : Finset N} (d : Dart E) (prev : Trail g f b (origin g d) A)
      (fresh : target g d ∉ A) (huse : usable g f d = true)
      (entry : b (target g d) = some (some d)) :
      Trail g f b (target g d) (insert (target g d) A)

theorem Trail.marked (h : Trail g f u x A) : ∀ a ∈ A, u a ≠ none := by
  induction h with
  | root h => simpa using (show u g.src ≠ none by rw [h]; simp)
  | next d prev fresh huse entry ih =>
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · rw [entry]; simp
    exact ih a ha

theorem Trail.keep (h : Trail g f u x A) (he : ∀ a, u a ≠ none → v a = u a) :
    Trail g f v x A := by
  induction h with
  | root h => exact .root ((he _ (by rw [h]; simp)).trans h)
  | next d prev fresh huse entry ih =>
    exact .next d ih fresh huse ((he _ (by rw [entry]; simp)).trans entry)

theorem Trail.can (h : Trail g f u x A) : g.Can f g.src x := by
  induction h with
  | root => exact .refl
  | next d _ _ huse _ ih => exact ih.tail (arc_iff.mpr ⟨d,rfl,rfl,huse⟩)

variable [DecidableEq E]

private theorem move {d : Dart E} {q : E → ℕ}
    (h : g.Path f g.src (origin g d) q A) (hf : target g d ∉ A)
    (hu : usable g f d = true) :
    g.Move q (origin g d) (target g d) (write q d) := by
  rcases d with ⟨_|_,e⟩
  · have he : q e = f e := h.fresh hf (.inr rfl)
    have hc : 0 < f e := of_decide_eq_true hu
    exact ⟨e,q e-1,rfl,Or.inr ⟨rfl,rfl,by omega,by omega⟩⟩
  · have he : q e = f e := h.fresh hf (.inl rfl)
    have hc : f e < g.cap e := of_decide_eq_true hu
    exact ⟨e,q e+1,rfl,Or.inl ⟨rfl,rfl,by omega,rfl⟩⟩

/-- The suffix already on the auxiliary stack is preserved. Rewinding
the path takes one transition per vertex. Forward replay takes one per
edge and changes just one wire at a time. -/
theorem Trail.replay (h : Trail g f u x A)
    (vs : List N) (es : List E) (start : E → ℕ) (r : Rows N E)
    (p : ℕ) (suffix : List (Dart E)) :
    ∃ L q, g.Path f g.src x q A ∧
      Within g vs es start (p,.back x suffix,⟨r,f,u⟩) (p,.send L,⟨r,f,u⟩) A.card ∧
      Within g vs es start (p,.send L,⟨r,f,u⟩) (p,.send suffix,⟨r,q,u⟩) A.card := by
  induction h generalizing suffix with
  | root h =>
    rw [card_singleton]
    refine ⟨suffix,f,.start,?_,(Within.refl _).mono (by decide)⟩
    apply Within.tick
    simp only [step,h]
    exact .refl _
  | @next A d prev fresh huse entry ih =>
    obtain ⟨L,q,hq,hb,hs⟩ := ih (d :: suffix)
    rw [card_insert_of_notMem fresh]
    refine ⟨L,write q d,.extend hq fresh (move hq fresh huse),?_,hs.trans ?_⟩
    · apply Within.tick
      simp only [step,entry]
      exact hb
    exact .tick (.refl _)

end DFVS.RamFlow
