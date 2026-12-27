import DFVS.Depth

/-!
Section 3.2. A boundary of a reachable region is a separator. Pushing it to
an important separator may restore vertices, but any such vertex lies in
the new reachable region. In particular it cannot reach an active terminal.
-/

namespace DFVS

open Finset
variable {V : Type*} {G : V → V → Prop} {W C L U X Y Z : Finset V}
variable {ρ : V → ℕ} {i : ℕ} {u v : V}

/-- Either the walk survives deletion of X, or it encounters X. -/
theorem Pos.hit (p : Pos G Y u v) (hu : u ∉ X) :
    Pos G X u v ∨ ∃ w ∈ X, Pos G Y u w ∧ (w = v ∨ Pos G Y w v) := by
  induction p with
  | @single v e =>
    by_cases hv : v ∈ X
    · exact .inr ⟨v, hv, .single e, .inl rfl⟩
    · exact .inl (.single ⟨hu, e.2.1, hv⟩)
  | @tail b c q e ih =>
    by_cases hc : c ∈ X
    · exact .inr ⟨c, hc, .tail q e, .inl rfl⟩
    rcases ih with q' | ⟨w, hw, hw', hb⟩
    · exact .inl (.tail q' ⟨Pos.right q', e.2.1, hc⟩)
    refine .inr ⟨w, hw, hw', .inr ?_⟩
    rcases hb with rfl | hb
    · exact .single e
    · exact .tail hb e

/-- A walk closing at a terminal violates strict compatibility. Any cycle
would close at some terminal since W itself is a feedback vertex set. -/
theorem Compatible.fvs (hc : Compatible G W Y ρ) (hW : FVS G W) : FVS G Y := by
  intro u p
  by_cases hu : u ∈ W
  · exact (lt_irrefl _) (hc hu hu p)
  rcases p.hit hu with q | ⟨w, hw, q, rfl | q'⟩
  · exact hW u q
  · exact hu hw
  · exact (lt_irrefl _) (hc hw hw (q'.trans q))

/-- Invariant (⋆) before processing i, in the graph after deleting C. -/
def Processed (G : V → V → Prop) (W C : Finset V) (ρ : V → ℕ) (i : ℕ) : Prop :=
  ∀ ⦃u v⦄, u ∈ W → v ∈ W → i < ρ u → Pos G C u v → ρ u < ρ v

variable [Fintype V] [DecidableEq V]

theorem Processed.advance (hp : Processed G W C ρ (i+1))
    (hs : Sep G W C (layer W ρ (i+1)) (active W ρ (i+1)) Z) :
    Processed G W (C ∪ Z) ρ i := by
  intro u v hu hv hi p
  rcases Nat.eq_or_lt_of_le hi with heq | hlt
  · have hL := mem_layer.mpr ⟨hu, heq.symm⟩
    by_contra! hle
    exact disjoint_left.mp hs.2 (mem_front.mpr ⟨u, hL, p⟩)
      (mem_active.mpr ⟨hv, by omega⟩)
  · exact hp hu hv hlt (p.mono subset_union_left)

open scoped Classical
private noncomputable def boundary (G : V → V → Prop) (C L Y : Finset V) : Finset V :=
  (Y \ C).filter (fun v => ∃ u, (u ∈ L ∨ ∃ w ∈ L, Pos G Y w u) ∧ G u v)

private theorem boundary_sub : boundary G C L Y ⊆ Y \ C :=
  filter_subset _ _

private theorem boundary_walk (hL : L ⊆ W) (hd : Disjoint Y W) (hu : u ∈ L)
    (p : Pos G (C ∪ boundary G C L Y) u v) : Pos G Y u v := by
  induction p with
  | @single v e =>
    refine .single ⟨disjoint_left.mp hd.symm (hL hu), e.2.1, ?_⟩
    intro hv
    have hvC : v ∉ C := fun h => e.2.2 (mem_union_left _ h)
    exact e.2.2 (mem_union_right _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hv, hvC⟩, u, .inl hu, e.2.1⟩))
  | @tail a v q e ih =>
    refine .tail ih ⟨Pos.right ih, e.2.1, ?_⟩
    intro hv
    have hvC : v ∉ C := fun h => e.2.2 (mem_union_left _ h)
    exact e.2.2 (mem_union_right _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hv, hvC⟩, a, .inr ⟨u, hu, ih⟩, e.2.1⟩))

private theorem boundary_sep (hd : Disjoint Y W) (hc : Compatible G W Y ρ) :
    Sep G W C (layer W ρ i) (active W ρ i) (boundary G C (layer W ρ i) Y) := by
  constructor
  · apply disjoint_left.mpr
    intro v hv hwc
    obtain ⟨hy, hn⟩ := mem_sdiff.mp (boundary_sub hv)
    exact (mem_union.mp hwc).elim (disjoint_left.mp hd hy) hn
  · apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨u, hu, hp⟩ := mem_front.mp hv
    have p := boundary_walk (filter_subset _ _) hd hu hp
    obtain ⟨hu, he⟩ := mem_layer.mp hu
    obtain ⟨hw, hle⟩ := mem_active.mp hw
    have := hc hu hw p
    omega

private theorem restored_mem (hL : L ⊆ W) (hd : Disjoint Y W) (hC : C ⊆ Y)
    (hz : Disjoint Z (W ∪ C)) (hdom : front G C L (boundary G C L Y) ⊆ front G C L Z)
    (hv : v ∈ Y) (hn : v ∉ (Y \ boundary G C L Y) ∪ Z) : v ∈ front G C L Z := by
  have hvZ : v ∉ Z := fun h => hn (mem_union_right _ h)
  have hvB : v ∈ boundary G C L Y := by
    by_contra hh
    exact hn (mem_union_left _ (mem_sdiff.mpr ⟨hv, hh⟩))
  have hv' : v ∉ C ∪ Z := fun h =>
    (mem_union.mp h).elim (mem_sdiff.mp (boundary_sub hvB)).2 hvZ
  obtain ⟨-, u, hu, e⟩ := mem_filter.mp hvB
  rcases hu with hu | ⟨w, hw, p⟩
  · have huC : u ∉ C := fun h => disjoint_left.mp hd (hC h) (hL hu)
    have huZ : u ∉ Z := fun h => disjoint_left.mp hz h (mem_union_left _ (hL hu))
    exact mem_front.mpr ⟨u, hu, .single ⟨fun h => (mem_union.mp h).elim huC huZ, e, hv'⟩⟩
  · have hsub : C ∪ boundary G C L Y ⊆ Y :=
      union_subset hC (boundary_sub.trans sdiff_subset)
    obtain ⟨a, ha, q⟩ := mem_front.mp (hdom (mem_front.mpr ⟨w, hw, p.mono hsub⟩))
    exact mem_front.mpr ⟨a, ha, .tail q ⟨q.right, e, hv'⟩⟩

/-- Lemma 6. A whole layer can be separated while retaining some compatible
solution of at most the original size. -/
theorem push_layer (hW : FVS G W) (hd : Disjoint Y W) (hc : Compatible G W Y ρ)
    (hC : C ⊆ Y) (hp : Processed G W C ρ i) :
    ∃ Z Y', Important G W C (layer W ρ i) (active W ρ i) Z ∧ C ∪ Z ⊆ Y' ∧
      Disjoint Y' W ∧ Y'.card ≤ Y.card ∧ FVS G Y' ∧ Compatible G W Y' ρ := by
  let L := layer W ρ i
  let B := boundary G C L Y
  have hB : B ⊆ Y \ C := boundary_sub
  obtain ⟨Z, hZ, hz, hdom⟩ := dominates (boundary_sep (C := C) (i := i) hd hc)
  let Y' := (Y \ B) ∪ Z
  have hsub : C ∪ Z ⊆ Y' := by
    refine union_subset_union ?_ (Subset.refl _)
    intro v hv
    exact mem_sdiff.mpr ⟨hC hv, fun hv' => (mem_sdiff.mp (hB hv')).2 hv⟩
  have hd' : Disjoint Y' W := by
    apply disjoint_left.mpr
    intro u hu hw
    rcases mem_union.mp hu with hu | hu
    · exact disjoint_left.mp hd (mem_sdiff.mp hu).1 hw
    · exact disjoint_left.mp hZ.1.1 hu (mem_union_left _ hw)
  have hb' : Y'.card ≤ Y.card := by
    calc
      Y'.card ≤ (Y \ B).card + Z.card := card_union_le _ _
      _ ≤ (Y \ B).card + B.card := Nat.add_le_add_left hz _
      _ = Y.card := card_sdiff_add_card_eq_card (hB.trans sdiff_subset)
  have hc' : Compatible G W Y' ρ := by
    intro u v hu hv p
    by_cases hvi : ρ v ≤ i
    · rcases p.hit (disjoint_left.mp hd.symm hu) with q | ⟨w, hw, q, hw'⟩
      · exact hc hu hv q
      have hin : w ∈ front G C L Z :=
        restored_mem (filter_subset _ _) hd hC hZ.1.1 hdom hw q.right
      have hout : v ∈ front G C L Z := by
        rcases hw' with rfl | r
        · exact hin
        obtain ⟨a, ha, hap⟩ := mem_front.mp hin
        exact mem_front.mpr ⟨a, ha, hap.trans (r.mono hsub)⟩
      exact False.elim (disjoint_left.mp hZ.1.2 hout (mem_active.mpr ⟨hv, hvi⟩))
    · by_cases hui : i < ρ u
      · exact hp hu hv hui (p.mono (subset_union_left.trans hsub))
      · omega
  exact ⟨Z, Y', hZ, hsub, hd', hb', hc'.fvs hW, hc'⟩

end DFVS
