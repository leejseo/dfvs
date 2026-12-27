import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation

/-! Finite directed graphs with loops. Deletion removes both endpoints of every
incident step. Positive walks are kept separate from reflexive reachability. -/

namespace DFVS
open Finset
variable {V : Type*} {G : V → V → Prop} {u v w : V} {X Y : Finset V}

def Pos (G : V → V → Prop) (X : Finset V) :=
  Relation.TransGen (fun u v => u ∉ X ∧ G u v ∧ v ∉ X)

def FVS (G : V → V → Prop) (X : Finset V) : Prop := ∀ v, ¬ Pos G X v v

theorem Pos.mono (h : Pos G Y u v) (hXY : X ⊆ Y) : Pos G X u v :=
  Relation.TransGen.mono (r := fun a b => a ∉ Y ∧ G a b ∧ b ∉ Y)
    (p := fun a b => a ∉ X ∧ G a b ∧ b ∉ X)
    (fun _ _ e => ⟨fun hu => e.1 (hXY hu), e.2.1, fun hv => e.2.2 (hXY hv)⟩) _ _ h

theorem Pos.left (h : Pos G X u v) : u ∉ X := by
  induction h with
  | single e => exact e.1
  | tail _ _ ih => exact ih

theorem Pos.right (h : Pos G X u v) : v ∉ X := by
  cases h with
  | single e => exact e.2.2
  | tail _ e => exact e.2.2

theorem Pos.trans (h : Pos G X u v) (h' : Pos G X v w) : Pos G X u w :=
  Relation.TransGen.trans h h'

theorem FVS.mono (h : FVS G X) (hXY : X ⊆ Y) : FVS G Y :=
  fun v p => h v (p.mono hXY)

open scoped Classical
variable [Fintype V] {S W C L U Q Z : Finset V}

noncomputable def Reach (G : V → V → Prop) (X S : Finset V) : Finset V :=
  univ.filter (fun v => v ∉ X ∧ ∃ u ∈ S, u = v ∨ Pos G X u v)

@[simp] theorem mem_Reach : v ∈ Reach G X S ↔ v ∉ X ∧ ∃ u ∈ S, u = v ∨ Pos G X u v := by
  simp [Reach]

variable [DecidableEq V]

/-- Region reached by the auxiliary source after redirecting the outgoing
arcs of L. Reaching L again counts as reaching the sink. -/
noncomputable def front (G : V → V → Prop) (C L Z : Finset V) : Finset V :=
  univ.filter (fun v => ∃ u ∈ L, Pos G (C ∪ Z) u v)

@[simp] theorem mem_front : v ∈ front G C L Z ↔ ∃ u ∈ L, Pos G (C ∪ Z) u v := by
  simp [front]

def Sep (G : V → V → Prop) (W C L U Z : Finset V) : Prop :=
  Disjoint Z (W ∪ C) ∧ Disjoint (front G C L Z) U

def Important (G : V → V → Prop) (W C L U Z : Finset V) : Prop :=
  Sep G W C L U Z ∧ (∀ Q, Sep G W C L U Q → Q ⊆ Z → Z ⊆ Q) ∧
    ∀ Q, Sep G W C L U Q → Q.card ≤ Z.card →
      front G C L Z ⊆ front G C L Q → front G C L Q ⊆ front G C L Z

theorem front_anti (G : V → V → Prop) (C L : Finset V) (h : Q ⊆ Z) :
    front G C L Z ⊆ front G C L Q := by
  intro v hv
  obtain ⟨u,hu,hp⟩ := mem_front.mp hv
  exact mem_front.mpr ⟨u,hu,hp.mono (union_subset_union (Subset.refl _) h)⟩

/-- Finite optimization form of the domination argument in Proposition 4. -/
theorem maximal_region {ok : Finset V → Prop} {region : Finset V → Finset V}
    (anti : Antitone region) (h : ok Q) :
    ∃ Z, (ok Z ∧ (∀ Y, ok Y → Y ⊆ Z → Z ⊆ Y) ∧
      ∀ Y, ok Y → Y.card ≤ Z.card → region Z ⊆ region Y → region Y ⊆ region Z) ∧
      Z.card ≤ Q.card ∧ region Q ⊆ region Z := by
  let A := univ.filter (fun Z => ok Z ∧ Z.card ≤ Q.card ∧ region Q ⊆ region Z)
  have memA {Y} : Y ∈ A ↔ ok Y ∧ Y.card ≤ Q.card ∧ region Q ⊆ region Y := by
    simp [A]
  obtain ⟨M,hM,maxM⟩ := A.exists_max_image (fun Z => (region Z).card)
    ⟨Q, memA.mpr ⟨h,le_rfl,Subset.refl _⟩⟩
  let B := A.filter (fun Z => (region M).card ≤ (region Z).card)
  obtain ⟨Z,hZ,minZ⟩ := B.exists_min_image Finset.card ⟨M,mem_filter.mpr ⟨hM,le_rfl⟩⟩
  obtain ⟨hZA,hMZ⟩ := mem_filter.mp hZ
  obtain ⟨hok,hc,hr⟩ := memA.mp hZA
  have inB (Y) (hy : ok Y) (hcy : Y.card ≤ Z.card) (hzy : region Z ⊆ region Y) : Y ∈ B :=
    mem_filter.mpr ⟨memA.mpr ⟨hy, hcy.trans hc, hr.trans hzy⟩, hMZ.trans (card_le_card hzy)⟩
  refine ⟨Z, ⟨hok,?_,?_⟩,hc,hr⟩
  · intro Y hy hyz
    exact (eq_of_subset_of_card_le hyz (minZ Y (inB Y hy (card_le_card hyz) (anti hyz)))).ge
  · intro Y hy hcy hzy
    have hYM := maxM Y (mem_filter.mp (inB Y hy hcy hzy)).1
    exact (eq_of_subset_of_card_le hzy (hYM.trans hMZ)).ge

theorem dominates (h : Sep G W C L U Q) :
    ∃ Z, Important G W C L U Z ∧ Z.card ≤ Q.card ∧ front G C L Q ⊆ front G C L Z :=
  maximal_region (region := front G C L) (fun _ _ h => front_anti G C L h) h

end DFVS
