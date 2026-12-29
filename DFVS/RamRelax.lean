import DFVS.RamPacked

/-!
# Raising labels on surviving arcs

Zeros specify the deleted vertices. On the other vertices the current labels
are lower bounds. If a decreasing labeling exists, every update preserves a
single such upper witness. If it does not, the same bound on the current
labels still gives a decreasing potential up to the first rejected arc.
The witness is used only in the proof.
-/
namespace DFVS.Indexed.Relax
open Finset Function
variable {n : ℕ}

def deletions (c : Fin n → ℕ) : Finset (Fin n) := univ.filter fun u => c u = 0

@[simp] theorem mem_deletions (c : Fin n → ℕ) (u : Fin n) :
    u ∈ deletions c ↔ c u = 0 := by simp [deletions]

def Feasible (es : List (Fin n × Fin n)) (c : Fin n → ℕ) :=
  FVS (relation n es) (deletions c)

def Good (es : List (Fin n × Fin n)) (c : Fin n → ℕ) : Prop :=
  ∀ u v, (u,v) ∈ es → c u = 0 ∨ c v = 0 ∨ c v < c u

structure Inv (es : List (Fin n × Fin n)) (c : Fin n → ℕ) : Prop where
  small : ∀ u, c u ≤ 2*n+2
  upper : Feasible es c → ∃ d, Good es d ∧ deletions d = deletions c ∧
    (∀ u, d u ≤ 2*n+2) ∧ ∀ u, c u ≤ d u

variable {es : List (Fin n × Fin n)} {c : Fin n → ℕ} {u v : Fin n}

theorem deletions_get (z : Vector ℕ n) :
    deletions z.get = read (Certificate.mask z) := by
  ext i
  rw [mem_deletions,Certificate.mem_mask]

theorem Good.feasible (h : Good es c) : Feasible es c := by
  let z := Vector.ofFn c
  have he : z.get = c := by
    funext i
    change (Vector.ofFn c)[i.val] = c i
    rw [Vector.getElem_ofFn]
  have hg : Good es z.get := he.symm ▸ h
  unfold Feasible
  rw [← he,deletions_get]
  exact Certificate.sound (z := z) hg

/-- The existence argument uses the verified component ranks on the
deduplicated graph. The resulting inequalities hold on the original list. -/
theorem witness {X : Finset (Fin n)} (hx : FVS (relation n es) X) :
    ∃ d, Good es d ∧ deletions d = X ∧ ∀ u, d u ≤ 2*n+2 := by
  let a := (Buckets.load n es).val
  have ha : a.Valid := Buckets.load_valid n es
  have hr : a.rel = relation n es := Buckets.load_rel n es
  have h : FVS a.rel (read (bits X)) := by rw [read_bits,hr]; exact hx
  let z := (Certificate.build a (bits X)).val
  have hg : Certificate.Good a.es z := Certificate.good ha h
  refine ⟨z.get,hg.transfer (es' := es) ?_,?_,Certificate.small ha (bits X)⟩
  · intro u v he
    change a.rel u v
    rw [hr]
    exact he
  · rw [deletions_get]
    simp only [z,Certificate.mask_build,read_bits]

theorem initial (es : List (Fin n × Fin n)) (hc : ∀ u, c u ≤ 1) : Inv es c := by
  refine ⟨fun u => (hc u).trans (by omega),?_⟩
  intro hf
  obtain ⟨d,hg,he,hs⟩ := witness hf
  refine ⟨d,hg,he,hs,fun u => ?_⟩
  have hzero : d u = 0 ↔ c u = 0 := by rw [← mem_deletions,he,mem_deletions]
  have := hc u
  omega

def labels (X : Finset (Fin n)) (u : Fin n) := if u ∈ X then 0 else 1

@[simp] theorem deletions_labels (X : Finset (Fin n)) : deletions (labels X) = X := by
  ext i
  simp [labels]

theorem labels_insert (X : Finset (Fin n)) (v : Fin n) :
    labels (insert v X) = update (labels X) v 0 := by
  funext i
  by_cases h : i = v
  · subst i; simp [labels]
  · simp [labels,h,update_of_ne]

theorem labels_le (X : Finset (Fin n)) (u : Fin n) : labels X u ≤ 1 := by
  unfold labels
  split <;> omega

theorem feasible_labels (es : List (Fin n × Fin n)) (X : Finset (Fin n)) :
    Feasible es (labels X) ↔ FVS (relation n es) X := by rw [Feasible,deletions_labels]

def raiseAt (c : Fin n → ℕ) (u v : Fin n) := update c u (c v+1)

theorem deletions_raiseAt (hu : 0 < c u) (v : Fin n) :
    deletions (raiseAt c u v) = deletions c := by
  ext i
  rw [mem_deletions,mem_deletions]
  by_cases he : i = u
  · subst i; simp [raiseAt,hu.ne']
  · rw [raiseAt,update_of_ne he]

theorem feasible_raiseAt (es : List (Fin n × Fin n)) (hu : 0 < c u) (v : Fin n) :
    Feasible es (raiseAt c u v) ↔ Feasible es c := by
  rw [Feasible,deletions_raiseAt hu,Feasible]

private theorem lower_bound {d : Fin n → ℕ} (hg : Good es d) (hle : ∀ i, c i ≤ d i)
    (he : (u,v) ∈ es) (hu : 0 < c u) (hv : 0 < c v) : c v+1 ≤ d u := by
  have hd := hg u v he
  have h₁ := hle u
  have h₂ := hle v
  omega

/-- A violation at the ceiling rules out every feasible completion. -/
theorem Inv.reject (h : Inv es c) (he : (u,v) ∈ es) (hu : 0 < c u) (hv : 0 < c v)
    (hb : 2*n+2 ≤ c v) : ¬Feasible es c := by
  intro hf
  obtain ⟨d,hg,_,hs,hle⟩ := h.upper hf
  have := lower_bound hg hle he hu hv
  exact (Nat.not_succ_le_self _) (this.trans ((hs u).trans hb))

/-- No change of upper witness is necessary, even if u and v coincide. -/
theorem Inv.raiseAt (h : Inv es c) (he : (u,v) ∈ es) (hu : 0 < c u) (hv : 0 < c v)
    (hb : c v < 2*n+2) : Inv es (raiseAt c u v) := by
  constructor
  · intro i
    by_cases hi : i = u
    · subst i; simpa [Relax.raiseAt] using Nat.succ_le_of_lt hb
    · rw [Relax.raiseAt,update_of_ne hi]
      exact h.small _
  · intro hf
    obtain ⟨d,hg,hd,hs,hle⟩ := h.upper ((feasible_raiseAt es hu v).mp hf)
    refine ⟨d,hg,hd.trans (deletions_raiseAt hu v).symm,hs,fun i => ?_⟩
    by_cases hi : i = u
    · subst i; simpa [Relax.raiseAt] using lower_bound hg hle he hu hv
    · rw [Relax.raiseAt,update_of_ne hi]
      exact hle _

theorem sum_lt (hle : c u ≤ c v) :
    (∑ i, c i) < ∑ i, raiseAt c u v i := by
  apply sum_lt_sum
  · intro i _
    by_cases hi : i = u
    · subst i; simp [raiseAt]; omega
    · rw [raiseAt,update_of_ne hi]
  · exact ⟨u,mem_univ _,by simp [raiseAt,hle]⟩

def room (c : Fin n → ℕ) := n*(2*n+2) - ∑ i, c i

theorem room_le (c : Fin n → ℕ) : room c ≤ n*(2*n+2) := Nat.sub_le _ _

theorem Inv.sum_le (h : Inv es c) : (∑ i, c i) ≤ n*(2*n+2) := by
  calc
    _ ≤ ∑ _ : Fin n, (2*n+2) := Finset.sum_le_sum fun i _ => h.small i
    _ = _ := by simp

theorem room_lt (h : Inv es c) (he : (u,v) ∈ es) (hu : 0 < c u) (hv : 0 < c v)
    (hle : c u ≤ c v) (hb : c v < 2*n+2) : room (raiseAt c u v) < room c := by
  have hs := (h.raiseAt he hu hv hb).sum_le
  have hi := sum_lt hle
  unfold room
  omega


/-! ## Exact size of the family of deletion sets

There are i undecided vertices. The first recursive call leaves the
next vertex in the graph. If r is positive the second call deletes it.
At zero budget the rest of the choices are forced.
-/

def leaves : ℕ → ℕ → ℕ
  | 0, _ => 1
  | i+1, 0 => leaves i 0
  | i+1, r+1 => leaves i (r+1) + leaves i r

@[simp] theorem leaves_zero (i : ℕ) : leaves i 0 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [leaves,ih]

theorem leaves_pos (i r : ℕ) : 0 < leaves i r := by
  induction i generalizing r with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    cases r with
    | zero => simp
    | succ r => rw [leaves]; exact (ih _).trans_le (Nat.le_add_right _ _)

theorem leaves_eq (i r : ℕ) : leaves i r = ∑ j ∈ range (r+1), i.choose j := by
  induction i generalizing r with
  | zero =>
    rw [leaves,sum_range_succ']
    simp
  | succ i ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [leaves,ih,ih,sum_range_succ' (fun j => i.choose j) (r+1),
        sum_range_succ' (fun j => (i+1).choose j) (r+1)]
      simp only [Nat.choose_succ_succ,sum_add_distrib,Nat.choose_zero_right]
      rw [add_comm _ (∑ j ∈ range (r+1), i.choose j),add_assoc]

theorem leaves_mono (i : ℕ) {r s : ℕ} (h : r ≤ s) : leaves i r ≤ leaves i s := by
  rw [leaves_eq,leaves_eq]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun _ _ _ => Nat.zero_le _)

theorem leaves_pow (i r : ℕ) : leaves i r ≤ 2^i := by
  induction i generalizing r with
  | zero => exact le_rfl
  | succ i ih =>
    cases r with
    | zero => rw [leaves_zero]; exact Nat.two_pow_pos _
    | succ r =>
      rw [leaves,pow_succ,mul_two]
      exact Nat.add_le_add (ih _) (ih _)

theorem leaves_all (i : ℕ) {r : ℕ} (h : i ≤ r) : leaves i r = 2^i := by
  refine le_antisymm (leaves_pow i r) ?_
  have he : leaves i i = 2^i := (leaves_eq i i).trans (Nat.sum_range_choose i)
  exact he.ge.trans (leaves_mono i h)

theorem leaves_poly (i r : ℕ) : leaves i r ≤ (i+1)^r := by
  induction i generalizing r with
  | zero => simp [leaves]
  | succ i ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [leaves]
      refine (Nat.add_le_add (ih (r+1)) (ih r)).trans ?_
      rw [pow_succ,pow_succ,← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem leaves_bound (i r : ℕ) : leaves i r ≤ min (2^i) ((i+1)^r) :=
  le_min (leaves_pow i r) (leaves_poly i r)

-- Check the empty tree, a truncated tree and an unrestricted tree.
example : leaves 0 3 = 1 := by decide
example : leaves 6 2 = 22 := by decide
example : leaves 6 9 = 64 := by decide

/-! ## Completions of a partial decision

The vertices with indices at least i have already been processed.
Among them, exactly X are to be deleted. The remaining r deletions
may be spent only on indices less than i.
-/

def Above (i : ℕ) (X : Finset (Fin n)) := ∀ u ∈ X, i ≤ u.val

def Ext (i r : ℕ) (X Y : Finset (Fin n)) :=
  X ⊆ Y ∧ Y.card ≤ X.card+r ∧ ∀ u ∈ Y, i ≤ u.val → u ∈ X

def Found (es : List (Fin n × Fin n)) (i r : ℕ) (X : Finset (Fin n)) :=
  ∃ Y, Ext i r X Y ∧ FVS (relation n es) Y

theorem ext_zero (r : ℕ) (X Y : Finset (Fin n)) : Ext 0 r X Y ↔ Y = X := by
  constructor
  · rintro ⟨h,_,h'⟩
    exact Subset.antisymm (fun u hu => h' u hu (Nat.zero_le _)) h
  · rintro rfl
    exact ⟨Subset.rfl,Nat.le_add_right _ _,fun _ hu _ => hu⟩

theorem ext_full (r : ℕ) (Y : Finset (Fin n)) : Ext n r ∅ Y ↔ Y.card ≤ r := by
  simp [Ext,fun u : Fin n => Nat.not_le_of_gt u.isLt]

private theorem ext_exhausted (i : ℕ) (X Y : Finset (Fin n)) :
    Ext i 0 X Y ↔ Y = X := by
  constructor
  · rintro ⟨h,hs,_⟩
    exact (eq_of_subset_of_card_le h hs).symm
  · rintro rfl
    exact ⟨Subset.rfl,le_rfl,fun _ hu _ => hu⟩

theorem ext_no (i : ℕ) (X Y : Finset (Fin n)) : Ext (i+1) 0 X Y ↔ Ext i 0 X Y := by
  rw [ext_exhausted,ext_exhausted]

theorem above_down (i : ℕ) {X : Finset (Fin n)} (h : Above (i+1) X) : Above i X :=
  fun u hu => (Nat.le_succ _).trans (h u hu)

theorem above_insert (v : Fin n) {X : Finset (Fin n)} (h : Above (v.val+1) X) :
    Above v.val (insert v X) := by
  intro u hu
  rcases mem_insert.mp hu with rfl | h'
  · exact le_rfl
  · exact above_down _ h u h'

theorem ext_succ (v : Fin n) (r : ℕ) {X : Finset (Fin n)}
    (h : Above (v.val+1) X) (Y : Finset (Fin n)) :
    Ext (v.val+1) (r+1) X Y ↔
      Ext v.val (r+1) X Y ∨ Ext v.val r (insert v X) Y := by
  have hx : v ∉ X := fun hv => (Nat.not_succ_le_self _) (h _ hv)
  have hcard := card_insert_of_notMem hx
  constructor
  · rintro ⟨hsub,hsize,hprev⟩
    by_cases hv : v ∈ Y
    · right
      refine ⟨insert_subset hv hsub,by omega,?_⟩
      intro u hu hlu
      rcases hlu.eq_or_lt with e | lt
      · exact mem_insert.mpr (Or.inl (Fin.ext e.symm))
      · exact mem_insert_of_mem (hprev u hu lt)
    · left
      refine ⟨hsub,hsize,?_⟩
      intro u hu hlu
      rcases hlu.eq_or_lt with e | lt
      · exact (hv ((show u = v from Fin.ext e.symm) ▸ hu)).elim
      · exact hprev u hu lt
  · rintro (⟨hsub,hsize,hprev⟩ | ⟨hsub,hsize,hprev⟩)
    · exact ⟨hsub,hsize,fun u hu hlu => hprev u hu ((Nat.le_succ _).trans hlu)⟩
    · refine ⟨(subset_insert _ _).trans hsub,by omega,?_⟩
      intro u hu hlu
      rcases mem_insert.mp (hprev u hu ((Nat.le_succ _).trans hlu)) with rfl | h'
      · omega
      · exact h'

end DFVS.Indexed.Relax
