import Induce

/-!
# One memory layout for a parent and both of its children

The parent occupies the same cells before and after the recursive calls.
We leave three scratch banks for the two promoted answers and their union.
The address calculation uses only bounds on the original graph. The
functions constructing examples of this layout are specifications of
a memory image, with no instruction charge for constructing an image.
-/
namespace DFVS.Flat.Store
open Cslib.WordRAM Induce

variable {V : Type} {d : Indexed.Data V} {p : Indexed.Division V}
  {key : V → ℕ} {R Q w : ℕ} {M N : Mem}

/-- Look up a bit of a sparse mask using the parent's list of live keys.
All holes in this particular representation are zero. -/
def bits (vs : List V) (key : V → ℕ) (a : Indexed.Mask V) (z : ℕ) :=
  (vs.any fun v => key v == z && a v).toNat

theorem at_key (hd : d.Valid) (hi : Function.Injective key) (a : Indexed.Mask V) (v : V) :
    bits d.vs key a (key v) = (a v).toNat := by
  unfold bits
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun ⟨u,_,h,e⟩ => hi h ▸ e, fun h => ⟨v,hd.verts.all v,rfl,h⟩⟩

def image (R : ℕ) (key : V → ℕ) (d : Indexed.Data V) (p : Indexed.Division V) (z : ℕ) : ℕ :=
  if z < R then bits d.vs key p.A z
  else if z < 2*R then bits d.vs key p.B (z-R)
  else if z < 3*R then bits d.vs key p.S (z-2*R)
  else if z < 8*R then 0
  else ((pack key d)[z-8*R]?).getD 0

structure Parent (M : Mem) (R : ℕ) (key : V → ℕ) (d : Indexed.Data V)
    (p : Indexed.Division V) : Prop where
  a : Marks M key p.A 0 (8*R)
  b : Marks M key p.B R (8*R)
  s : Marks M key p.S (2*R) (8*R)
  graph : Block.HoldsList (8*R) (pack key d) M

theorem realizes (hd : d.Valid) (hi : Function.Injective key) (hk : ∀ v, key v < R)
    (p : Indexed.Division V) : Parent (image R key d p) R key d p := by
  refine ⟨⟨fun v => by have := hk v; omega,?_⟩,⟨fun v => by have := hk v; omega,?_⟩,
    ⟨fun v => by have := hk v; omega,?_⟩,?_⟩
  · intro v
    simp only [image,Nat.add_zero,if_pos (hk v),at_key hd hi]
  · intro v
    have := hk v
    rw [image,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel,at_key hd hi]
  · intro v
    have := hk v
    rw [image,if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel,at_key hd hi]
  intro i
  change image R key d p (8*R+i.val) = (pack key d)[i.val]
  rw [image,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    Nat.add_sub_cancel_left,List.getElem?_eq_getElem i.isLt]
  rfl

private theorem small_words (hk : ∀ v, key v < R) (es : List (V × V)) :
    ∀ z ∈ words key es, z < R := by
  induction es with
  | nil => simp [words]
  | cons e es ih =>
    simp only [words,List.mem_cons]
    rintro z (rfl|rfl|h)
    · exact hk _
    · exact hk _
    · exact ih _ h

theorem image_fits (hk : ∀ v, key v < R) (d : Indexed.Data V) (p : Indexed.Division V)
    (h : Fits w (R+1)) (z : ℕ) : Fits w (image R key d p z) := by
  have bit (a : Indexed.Mask V) (z : ℕ) : Fits w (bits d.vs key a z) := by
    unfold bits
    cases List.any d.vs (fun v => key v == z && a v) <;> apply h.of_le <;> simp
  unfold image
  split_ifs
  · exact bit _ _
  · exact bit _ _
  · exact bit _ _
  · exact h.of_le (by omega)
  apply h.of_le
  cases he : (pack key d)[z-8*R]? with
  | none => exact Nat.zero_le _
  | some a =>
    have hm := List.mem_of_getElem? he
    rcases List.mem_append.mp hm with u|u
    · exact Nat.le_succ_of_le (Nat.le_of_lt (small_words hk (diag d.vs) _ u))
    · exact Nat.le_succ_of_le (Nat.le_of_lt (small_words hk d.es _ u))

/-- The same width as for the controller with an input header. -/
def width (Q : ℕ) := Q.log2 + 5

theorem capacity (hq : d.vol ≤ Q) (hr : R ≤ Q) (key : V → ℕ) :
    Fits (width Q) (8*R+(pack key d).length+2*(pack key d).length) := by
  unfold Indexed.Data.vol at hq
  have ht : Q < 2^(Q.log2+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  rw [Fits,width,show Q.log2+5 = Q.log2+1+4 by omega,pow_add,length_pack]
  omega

/-- The graph and the three masks survive the interval used for both children. -/
theorem Parent.frame (h : Parent M R key d p) (hh : ∀ v, key v < R)
    (he : ∀ z, z < 3*R ∨ (8*R ≤ z ∧ z < 8*R+(pack key d).length) → N z = M z) :
    Parent N R key d p := by
  refine ⟨⟨h.a.below,fun v => (he _ (.inl (by have := hh v; omega))).trans (h.a.read v)⟩,
          ⟨h.b.below,fun v => (he _ (.inl (by have := hh v; omega))).trans (h.b.read v)⟩,
          ⟨h.s.below,fun v => (he _ (.inl (by have := hh v; omega))).trans (h.s.read v)⟩,
          h.graph.frame fun z lo hi => he z (.inr ⟨lo,hi⟩)⟩

variable [Fintype V]

theorem fork (h : Parent M R key d p) (hk : ∀ v, key v < R)
    (hq : d.vol ≤ Q) (hr : R ≤ Q) :
    let L := (pack key d).length
    let j := 8*R+L
    ∃ T N, Produces (width Q) M T key d p.A (8*R) j 0 ∧
      Produces (width Q) T N key d p.B (8*R) (j+(result key d p.A).length) R ∧
      Writes M j (result key d p.A ++ result key d p.B) N ∧
      Parent N R key d p := by
  obtain ⟨T,N,h₁,h₂,hw⟩ := children d p h.a h.b h.graph le_rfl (capacity hq hr key)
  exact ⟨T,N,h₁,h₂,hw,h.frame hk (fun z hz => hw.away z (.inl (by omega)))⟩

end DFVS.Flat.Store
