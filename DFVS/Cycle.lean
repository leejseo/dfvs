import DFVS.SCC
import DFVS.Reduction

/-!
# Detecting cyclic vertices by scanning the arcs once after SCC labelling

A vertex is on a positive closed walk precisely when it is the head of an
arc internal to a component. We work on the original vertex type even
after deleting X. Isolated vertices cause no false positives.
-/
namespace DFVS.Cycle
open Finset Relation
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : V → V → Prop} {X : Finset V} {x : V}

def live (G : V → V → Prop) (X : Finset V) (u v : V) :=
  u ∉ X ∧ G u v ∧ v ∉ X

def edges (G : V → V → Prop) :=
  (univ : Finset (V × V)).filter fun e => G e.1 e.2

theorem live_count_le (G : V → V → Prop) (X : Finset V) :
    Compression.arcCount (live G X) ≤ Compression.arcCount G := by
  apply card_le_card
  exact fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.2.1⟩

def marks (H : V → V → Prop) (r : V → ℕ) :=
  ((edges H).filter fun e => r e.1 = r e.2).image Prod.snd

theorem marks_spec {r : V → ℕ}
    (anti : ∀ ⦃a b⦄, ReflTransGen (live G X) a b → r b ≤ r a)
    (tied : ∀ ⦃a b⦄, r a = r b → ReflTransGen (live G X) a b) :
    x ∈ marks (live G X) r ↔ Pos G X x x := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp h
    obtain ⟨he,hr⟩ := mem_filter.mp he
    have hstep : live G X a b := (mem_filter.mp he).2
    have hback : ReflTransGen (live G X) b a := tied hr.symm
    rcases reflTransGen_iff_eq_or_transGen.mp hback with rfl | hp
    · exact .single hstep
    · exact hp.tail hstep
  · intro h
    change TransGen (live G X) x x at h
    cases h with
    | single h =>
      exact mem_image.mpr ⟨(x,x),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩,rfl⟩
    | @tail a _ p e =>
      have heq : r a = r x := le_antisymm (anti p.to_reflTransGen) (anti (.single e))
      exact mem_image.mpr ⟨(a,x),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,heq⟩,rfl⟩

def cyclic (G : V → V → Prop) (X : Finset V) :=
  marks (live G X) (SCC.rank (live G X))

@[simp] theorem mem_cyclic : x ∈ cyclic G X ↔ Pos G X x x :=
  marks_spec (fun _ _ h => SCC.anti _ h) (fun _ _ h => SCC.tied _ h)

theorem acyclic_iff : FVS G X ↔ cyclic G X = ∅ := by
  simp only [FVS, eq_empty_iff_forall_notMem, mem_cyclic]

/-- The graph decision used in the traversal and in regionPlan. -/
instance decideFVS (G : V → V → Prop) (X : Finset V) : Decidable (FVS G X) :=
  decidable_of_iff (cyclic G X = ∅) acyclic_iff.symm

def pivot (h : (cyclic G X).Nonempty) : V :=
  (cyclic G X).toList.head (by
    obtain ⟨v,hv⟩ := h
    exact List.ne_nil_of_mem (mem_toList.mpr hv))

theorem pivot_spec (h : (cyclic G X).Nonempty) :
    Pos G X (pivot h) (pivot h) :=
  mem_cyclic.mp (mem_toList.mp (List.head_mem _))

def visits (G : V → V → Prop) (X : Finset V) :=
  SCC.visits (live G X) + (Fintype.card V + Compression.arcCount G)

theorem visits_le (G : V → V → Prop) (X : Finset V) :
    visits G X ≤ 3 * (Fintype.card V + Compression.arcCount G) := by
  unfold visits
  rw [SCC.visits_eq]
  change 2 * (Fintype.card V + Compression.arcCount (live G X)) + _ ≤ _
  have := live_count_le G X
  omega

end
end DFVS.Cycle
