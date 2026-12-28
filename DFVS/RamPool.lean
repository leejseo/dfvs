import DFVS.RamSides
import DFVS.Choices

/-!
# Reading a cut or a terminal trace

For a cut, use the boundary at the specified leaf. For a terminal trace
we stream the subsets of the terminal list. A subset passes if a path
through the binary tree witnesses its inclusion in the projected side.
No comparison between leaves and no ranking of vertex names is needed.
-/
namespace DFVS.Indexed.Data
open Finset Cut
variable {V : Type} [DecidableEq V] [Fintype V]
variable (d : Data V) (W C S T U : Mask V) (p : ℕ)

def chooseCut (j : ℕ) : Code (Mask V) := do
  let r ← d.isolate C
  let y ← r.side W S zero U p j
  match y with
  | none => return zero
  | some a => r.boundary a

section
omit [DecidableEq V] [Fintype V]
theorem vol_pos (d : Data V) : 0 < d.vol := by unfold vol; omega

theorem small (d : Data V) {i j : ℕ} (h : i ≤ j) : 2^i*d.vol ≤ 2^j*d.vol :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

theorem unit_cost (d : Data V) (i : ℕ) : d.vol ≤ 2^i*d.vol :=
  (one_mul d.vol).symm.le.trans (Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by decide)))

end
variable {d}
theorem Valid.chooseCut_time (h : d.Valid) (j : ℕ) :
    (d.chooseCut W C S U p j).time ≤ 2^(2*p+13)*d.vol := by
  let r := (d.isolate C).val
  have hv : r.vol ≤ d.vol := d.isolate_vol C
  have ht := ((h.isolate C).side_time W S zero U p j).trans (Nat.mul_le_mul_left _ hv)
  have hl := d.unit_cost (2*p)
  rw [pow_add,mul_right_comm] at ht
  rw [pow_add,mul_right_comm]
  simp only [chooseCut,Code.time_bind,time_isolate]
  split
  · rw [Code.time_pure]; unfold Data.vol at *; omega
  · rw [time_boundary]; unfold Data.vol at *; unfold r at *; omega

theorem Valid.chooseCut_exists (h : d.Valid) {Z : Finset V} (hs : read S ⊆ read W)
    (hu : read U ⊆ read W) (hz : Important d.rel (read W) (read C) (read S) (read U) Z)
    (hp : Z.card ≤ p) :
    ∃ j : Fin (4^p), read (d.chooseCut W C S U p j.val).val = Z := by
  let r := (d.isolate C).val
  have cov := (h.isolate C).cover W S zero U p
  have hr : r.rel = residual d.rel (read C) := d.isolate_rel C
  rw [read_zero,hr] at cov
  obtain ⟨Y,hY,he⟩ := mem_image.mp (realized_of_cover cov hs hu hz hp)
  obtain ⟨j,hj,hv⟩ := ((h.isolate C).side_iff W S zero U p Y).mp hY
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hv
  refine ⟨⟨j,hj⟩,?_⟩
  simp only [chooseCut,Code.val_bind,ha,(h.isolate C).boundary]
  rw [hr,he]

def anyPath (f : ℕ → Code Bool) : ℕ → Code Bool
  | 0 => return false
  | j+1 => do
    let b ← f j
    if b then return true else anyPath f j

theorem anyPath_spec (f : ℕ → Code Bool) (n : ℕ) :
    (anyPath f n).val = true ↔ ∃ j < n, (f j).val = true := by
  induction n with
  | zero => simp [anyPath]
  | succ n ih =>
    simp only [anyPath,Code.val_bind]
    by_cases hb : (f n).val = true
    · rw [if_pos hb]; exact ⟨fun _ => ⟨n,by omega,hb⟩,fun _ => rfl⟩
    · rw [if_neg hb,ih]
      exact ⟨fun ⟨j,hj,he⟩ => ⟨j,by omega,he⟩,fun ⟨j,hj,he⟩ =>
        ⟨j,by have : j ≠ n := fun e => hb (e ▸ he); omega,he⟩⟩

theorem anyPath_time (f : ℕ → Code Bool) (n c : ℕ) (hc : ∀ j, (f j).time ≤ c) :
    (anyPath f n).time ≤ n*(c+2)+1 := by
  induction n with
  | zero => simp [anyPath]
  | succ n ih =>
    have := hc n
    rw [anyPath,Code.time_bind,add_mul,one_mul]
    split
    · rw [Code.time_pure]; omega
    · omega

def radix (p : ℕ) := Code.clock (fun x : ℕ => 4*x) p 1

@[simp] theorem val_radix (p : ℕ) : (radix p).val = 4^p := by
  simp only [radix,Code.val_clock]
  induction p with
  | zero => rfl
  | succ p ih => rw [Function.iterate_succ_apply',ih,pow_succ']

variable (d)
def witness (B : Mask V) (j : ℕ) : Code Bool := do
  let y ← d.side W S T zero p j
  match y with
  | none => return false
  | some a =>
    let z ← d.boundary a
    let r ← d.reach S z
    d.subset B r

def test (s : ℕ) (B : Mask V) : Code Bool := do
  let n ← d.card B
  if n = s then
    let m ← radix p
    anyPath (d.witness W S T p B) m
  else return false

variable {d}


theorem Valid.witness_iff (h : d.Valid) (B : Mask V) :
    (anyPath (d.witness W S T p B) (4^p)).val = true ↔
    ∃ Y ∈ d.leaves W S T zero p, read B ⊆ Reach d.rel (Cut.boundary d.rel Y) (read S) := by
  rw [anyPath_spec]
  constructor
  · rintro ⟨j,hj,he⟩
    simp only [witness,Code.val_bind] at he
    cases hy : (d.side W S T zero p j).val with
    | none => simp [hy] at he
    | some a =>
      refine ⟨read a,(h.side_iff W S T zero p _).mpr ⟨j,hj,by rw [hy]; rfl⟩,?_⟩
      simpa only [hy,Code.val_bind,h.subset,h.reach,h.boundary] using he
  · rintro ⟨Y,hY,he⟩
    obtain ⟨j,hj,hy⟩ := (h.side_iff W S T zero p _).mp hY
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact ⟨j,hj,by simpa only [witness,Code.val_bind,ha,h.subset,h.reach,h.boundary] using he⟩

theorem Valid.test_iff (h : d.Valid) (s : ℕ) (B : Mask V) :
    (d.test W S T p s B).val = true ↔ (read B).card = s ∧
    ∃ R ∈ gateSides d.rel (read W) (read S) (read T) p, read B ⊆ R := by
  have cov := h.cover W S T zero p
  rw [read_zero] at cov
  simp only [test,Code.val_bind,h.card]
  split
  next he =>
    rw [Code.val_bind,val_radix,h.witness_iff, and_iff_right he]
    constructor
    · rintro ⟨Y,hY,hb⟩
      obtain ⟨hy,hp⟩ := cov.1 Y hY
      obtain ⟨R,hr,hsub,_⟩ := gate_dominates (projected hy) ((price_projection hy.1).trans hp)
      exact ⟨R,hr,hb.trans hsub⟩
    · rintro ⟨R,hR,hb⟩
      obtain ⟨hr,hp,_⟩ := mem_gateSides.mp hR
      obtain ⟨Y,hY,hry,_⟩ := cov.2 R hr.1 hp R (Subset.refl _) hr.2
      exact ⟨Y,hY,hb.trans (internal_projection hr.2 (cov.1 _ hY).1.1 hry)⟩
  next he => simp [he]

theorem Valid.trace_family (h : d.Valid) {D s : ℕ} (hs : s ≠ 0) :
    (d.isolate C).val.family T ((d.isolate C).val.test W (diff S C) T (D+s) s) =
      candidate d.rel (read W) (read C) (read S) (read T) D s := by
  ext B
  let r := (d.isolate C).val
  have hr : r.rel = residual d.rel (read C) := d.isolate_rel C
  rw [← read_bits B,(h.isolate C).mem_family,(h.isolate C).test_iff,read_bits,hr,read_diff,
    candidate_iff hs]
  constructor
  · rintro ⟨ht,hc,R,hR,hb⟩
    exact ⟨R,hR,subset_inter hb ht,hc⟩
  · rintro ⟨R,hR,hb,hc⟩
    exact ⟨hb.trans inter_subset_right,hc,R,hR,hb.trans inter_subset_left⟩

theorem Valid.witness_time (h : d.Valid) (B : Mask V) (j : ℕ) :
    (d.witness W S T p B j).time ≤ 2^(2*p+12)*d.vol := by
  have ht := h.side_time W S T zero p j
  have hl := d.unit_cost (2*p)
  rw [pow_add,mul_right_comm] at ht
  rw [pow_add,mul_right_comm]
  simp only [witness,Code.time_bind]
  split
  · rw [Code.time_pure]; unfold Data.vol at *; omega
  next a _ =>
    simp only [Code.time_bind,time_boundary,time_subset]
    have := d.time_reach S (d.boundary a).val
    unfold Data.vol at *
    omega

theorem Valid.test_time (h : d.Valid) (s : ℕ) (B : Mask V) :
    (d.test W S T p s B).time ≤ 2^(4*p+13)*d.vol := by
  have ht := anyPath_time _ (4^p) _ (h.witness_time W S T p B)
  have hp : p+1 ≤ 2^p := Nat.lt_two_pow_self
  have hl := d.unit_cost (4*p)
  have hn := d.small (show p ≤ 4*p by omega)
  have hx : 2^p ≤ 2^p*d.vol := Nat.le_mul_of_pos_right _ d.vol_pos
  have hy : 4^p ≤ 2^(4*p)*d.vol := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ d.vol_pos)
    rw [show 4 = 2^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_add,← mul_assoc,show 4^p*2^(2*p+12) = 2^(4*p)*2^12 by
    rw [show 4 = 2^2 by decide,← pow_mul,← pow_add,← pow_add]; congr 1; omega,
    mul_right_comm] at ht
  rw [pow_add,mul_right_comm]
  simp only [test,Code.time_bind,time_card]
  split
  · simp only [Code.time_bind,val_radix]
    have he : (radix p).time = p+1 := Code.time_clock _ _ _
    rw [he]
    unfold Data.vol at *
    omega
  · rw [Code.time_pure]; unfold Data.vol at *; omega


variable (d)

/-- Reject oversized inputs before streaming any subsets. This bounds
the work even on tickets which do not follow a sweep. -/
def traceChoice (h b D s j : ℕ) : Code (Mask V) := do
  let n ← d.card T
  if n ≤ h ∧ D+s ≤ h+b then
    let r ← d.isolate C
    r.select T (r.test W (diff S C) T (D+s) s) j
  else return zero

variable {d}

theorem Valid.trace_exists (hd : d.Valid) {h b D s : ℕ} (ht : (read T).card ≤ h)
    (hp : D+s ≤ h+b) (hs : s ≠ 0) {B : Finset V}
    (hb : B ∈ candidate d.rel (read W) (read C) (read S) (read T) D s) :
    ∃ j : Fin (cap D s), read (d.traceChoice W C S T h b D s j.val).val = B := by
  let r := (d.isolate C).val
  let f := r.test W (diff S C) T (D+s) s
  have he : r.family T f = _ := hd.trace_family W C S T (D := D) hs
  have hc : (r.family T f).card ≤ cap D s := by
    rw [he]
    exact le_min card_candidate (card_candidate_sharp (by omega))
  obtain ⟨j,hj⟩ := (hd.isolate C).select_exists (he.symm ▸ hb) hc
  exact ⟨j,by simpa only [traceChoice,Code.val_bind,hd.card,if_pos (And.intro ht hp)] using hj⟩

theorem Valid.trace_time (hd : d.Valid) (h b D s j : ℕ) :
    (d.traceChoice W C S T h b D s j).time ≤ 2^(5*(h+b)+16)*d.vol := by
  simp only [traceChoice,Code.time_bind,time_card]
  have hv := d.unit_cost (5*(h+b))
  rw [pow_add,mul_right_comm]
  split
  next e =>
    rw [Code.time_bind,time_isolate]
    let r := (d.isolate C).val
    have hn : (r.card T).val ≤ h := by rw [(hd.isolate C).card,← hd.card]; exact e.1
    have hr : r.vol ≤ d.vol := d.isolate_vol C
    have ht := r.time_select T _ j _ ((hd.isolate C).test_time W (diff S C) T (D+s) s)
    have ha := r.unit_cost (4*(D+s))
    have hb' : 2^(4*(D+s)+13)*r.vol+2+(2*r.vs.length+3) ≤ 2^(4*(D+s)+14)*r.vol := by
      rw [pow_add,pow_add (2:ℕ) (4*(D+s)) 14,mul_right_comm,mul_right_comm (2^(4*(D+s))) (2^14)]
      unfold Data.vol at *
      omega
    have hy := ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') 2)
    rw [← mul_assoc,← pow_add] at hy
    have hx := hy.trans (Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show (r.card T).val+(4*(D+s)+14) ≤ 5*(h+b)+14 by omega)) hr) 2)
    rw [pow_add,mul_right_comm] at hx
    unfold r at hx
    unfold Data.vol at *
    omega
  · rw [Code.time_pure]; unfold Data.vol at *; omega

end DFVS.Indexed.Data
