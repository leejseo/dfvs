import DFVS.RamFlowMachine

/-! Exact initialization costs for the indexed residual flow machine. -/
namespace DFVS.RamFlow
open Flow Finset Function
universe u
variable {N E : Type u} [DecidableEq N] [DecidableEq E] {vs : List N} {es : List E}

/-- Static properties of the table. Both occurrences of a loop are in
its unique incident row. -/
structure Indexed [Fintype N] (g : Network N E) (r : Rows N E) (m : ℕ) : Prop where
  mem : ∀ v d, d ∈ r v ↔ origin g d = v
  total : ∑ v, (r v).length = 2*m

omit [DecidableEq E] in
private theorem put_mem (g : Network N E) (r : Rows N E) (d b : Dart E) (v : N) :
    b ∈ prepend g r d v ↔ (origin g d = v ∧ b = d) ∨ b ∈ r v := by
  by_cases h : origin g d = v
  · subst v
    simp [prepend]
  simp [prepend,update_of_ne (Ne.symm h),h]

omit [DecidableEq E] in
private theorem load_mem (g : Network N E) (r : Rows N E) (e : E) (d : Dart E) (v : N) :
    d ∈ loadWire g r e v ↔ (d.2 = e ∧ origin g d = v) ∨ d ∈ r v := by
  rw [loadWire,put_mem,put_mem]
  rcases d with ⟨_|_,a⟩ <;> by_cases h : a = e
  all_goals first | subst a; simp | simp [h]

omit [DecidableEq E] in
private theorem put_total [Fintype N] (g : Network N E) (r : Rows N E) (d : Dart E) :
    (∑ v, (prepend g r d v).length) = (∑ v, (r v).length) + 1 := by
  rw [← sum_erase_add _ _ (mem_univ (origin g d)),
    ← sum_erase_add _ (fun v => (r v).length) (mem_univ (origin g d))]
  have he : ∀ v ∈ univ.erase (origin g d), (prepend g r d v).length = (r v).length := by
    intro v hv
    rw [prepend,update_of_ne (mem_erase.mp hv).1]
  rw [sum_congr rfl he]
  simp [prepend,add_assoc]

private theorem wipe_steps (g : Network N E) (vs : List N) (es : List E)
    (start : E → ℕ) (L : List N) (p : ℕ) (w : Banks N E) :
    ∃ r : Rows N E, (∀ v, r v = if v ∈ L then [] else w.rows v) ∧
      Within g vs es start (p,.wipe L,w) (p,.load es,⟨r,w.flow,w.parent⟩) (L.length+1) := by
  induction L generalizing w with
  | nil => exact ⟨w.rows,by simp,.tick (.refl _)⟩
  | cons v L ih =>
    obtain ⟨r,hr,ht⟩ := ih {w with rows := update w.rows v []}
    refine ⟨r,?_,?_⟩
    · intro u
      rw [hr]
      by_cases h : u = v
      · subst u; simp
      simp [h]
    rw [List.length_cons]
    exact Within.tick ht

private theorem load_steps [Fintype N] (g : Network N E) (vs : List N) (es : List E)
    (start : E → ℕ) (L : List E) (p : ℕ) (w : Banks N E) :
    ∃ (r : Rows N E) (f : E → ℕ),
      (∀ v d, d ∈ r v ↔ (d.2 ∈ L ∧ origin g d = v) ∨ d ∈ w.rows v) ∧
      (∀ e, f e = if e ∈ L then start e else w.flow e) ∧
      (∑ v, (r v).length) = (∑ v, (w.rows v).length) + 2*L.length ∧
      Within g vs es start (p,.load L,w) (p,.clear vs,⟨r,f,w.parent⟩) (L.length+1) := by
  induction L generalizing w with
  | nil => exact ⟨w.rows,w.flow,by simp,by simp,by simp,.tick (.refl _)⟩
  | cons e L ih =>
    obtain ⟨r,f,hr,hf,hc,ht⟩ :=
      ih {w with rows := loadWire g w.rows e,flow := update w.flow e (start e)}
    refine ⟨r,f,?_,?_,?_,?_⟩
    · intro v d
      simp only [hr,load_mem,List.mem_cons]
      tauto
    · intro a
      rw [hf]
      by_cases h : a = e
      · subst a; simp
      simp [h]
    · simp only [List.length_cons,loadWire,put_total] at hc ⊢
      omega
    rw [List.length_cons]
    exact Within.tick ht

theorem setup_steps [Fintype N] (g : Network N E)
    (hv : Enum vs) (he : Enum es) (start : E → ℕ) (p : ℕ) (w : Banks N E) :
    ∃ r, Indexed g r es.length ∧
      Within g vs es start (initial vs p w) (p,.clear vs,⟨r,start,w.parent⟩)
        (vs.length+es.length+2) := by
  obtain ⟨r,hr,ht⟩ := wipe_steps g vs es start vs p w
  have er : r = fun _ => [] := by funext v; rw [hr,if_pos (hv.all _)]
  subst r
  obtain ⟨s,f,hs,hf,hc,ht'⟩ := load_steps g vs es start es p ⟨fun _ => [],w.flow,w.parent⟩
  have ef : f = start := by funext e; rw [hf,if_pos (he.all _)]
  subst f
  refine ⟨s,⟨?_,?_⟩,(ht.trans ht').mono (by omega)⟩
  · intro v d; simpa [he.all _] using hs v d
  simpa using hc

private theorem clear_steps (g : Network N E) (vs : List N) (es : List E)
    (start : E → ℕ) (L : List N) (p : ℕ) (w : Banks N E) :
    ∃ b : Parent N E, (∀ v, b v = if v ∈ L then none else w.parent v) ∧
      Within g vs es start (p,.clear L,w)
        (p,.scan [w.rows g.src],⟨w.rows,w.flow,update b g.src (some none)⟩) (L.length+1) := by
  induction L generalizing w with
  | nil => exact ⟨w.parent,by simp,.tick (.refl _)⟩
  | cons v L ih =>
    obtain ⟨b,hb,ht⟩ := ih {w with parent := update w.parent v none}
    refine ⟨b,?_,?_⟩
    · intro u
      rw [hb]
      by_cases h : u = v
      · subst u; simp
      simp [h]
    rw [List.length_cons]
    exact Within.tick ht

def root (g : Network N E) : Parent N E :=
  update (fun _ => none) g.src (some none)

theorem init_search (g : Network N E) (hv : Enum vs) (es : List E) (start : E → ℕ)
    (p : ℕ) (w : Banks N E) :
    Within g vs es start (p,.clear vs,w)
      (p,.scan [w.rows g.src],⟨w.rows,w.flow,root g⟩) (vs.length+1) := by
  obtain ⟨b,hb,ht⟩ := clear_steps g vs es start vs p w
  have eb : b = fun _ => none := by funext v; rw [hb,if_pos (hv.all _)]
  subst b
  exact ht

end DFVS.RamFlow
