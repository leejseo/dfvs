import DFVS.RamGraphSearch

/-!
# Certificates by decreasing labels

A zero denotes a deleted vertex. Positive entries must decrease strictly
along every arc with two surviving endpoints. To construct the labels,
we number the strongly connected components of the surviving graph and
shift the ranks by one. The certificate is stored in input vertex order.
-/

namespace DFVS.Indexed.Certificate
open Cut.Net
variable {n : ℕ}

/-- One local test per input arc, including loops and repetitions. -/
def Good (es : List (Fin n × Fin n)) (z : Vector ℕ n) : Prop :=
  ∀ u v, (u,v) ∈ es → z.get u = 0 ∨ z.get v = 0 ∨ z.get v < z.get u

def mask (z : Vector ℕ n) : Mask (Fin n) := fun v => decide (z.get v = 0)

theorem mem_mask (z : Vector ℕ n) (v : Fin n) :
    v ∈ read (mask z) ↔ z.get v = 0 := by simp [mask]

variable {es : List (Fin n × Fin n)} {z : Vector ℕ n}

/-- The verifier can use the raw input list, even when the solver has
discarded repeated arcs or changed their order. -/
theorem Good.transfer {es' : List (Fin n × Fin n)} (h : Good es z)
    (sub : ∀ u v, (u,v) ∈ es' → (u,v) ∈ es) : Good es' z :=
  fun u v he => h u v (sub u v he)

theorem Good.decrease (hg : Good es z) {u v : Fin n}
    (h : Pos (fun x y => (x,y) ∈ es) (read (mask z)) u v) : z.get v < z.get u := by
  have step {x y : Fin n} (hx : x ∉ read (mask z)) (he : (x,y) ∈ es)
      (hy : y ∉ read (mask z)) : z.get y < z.get x := by
    exact ((hg _ _ he).resolve_left (fun e => hx ((mem_mask _ _).mpr e))).resolve_left
      (fun e => hy ((mem_mask _ _).mpr e))
  induction h with
  | single e => exact step e.1 e.2.1 e.2.2
  | tail _ e ih => exact (step e.1 e.2.1 e.2.2).trans ih

theorem sound (hg : Good es z) :
    FVS (fun u v => (u,v) ∈ es) (read (mask z)) :=
  fun _ h => lt_irrefl _ (hg.decrease h)

/-- Fill the certificate in increasing order, reserving n words once. -/
def entries (f : Fin n → ℕ) : (j : ℕ) → j ≤ n → Code (Vector ℕ j)
  | 0, _ => pure (Vector.emptyWithCapacity n)
  | j+1, h => do
    let xs ← entries f j (Nat.le_of_succ_le h)
    return xs.push (f ⟨j,h⟩)

private theorem entries_get (f : Fin n → ℕ) (j : ℕ) (h : j ≤ n) (v : Fin j) :
    (entries f j h).val.get v = f (Fin.castLE h v) := by
  induction j with
  | zero => exact Fin.elim0 v
  | succ j ih =>
    rw [entries,Code.val_bind,Code.val_pure]
    change ((entries f j (Nat.le_of_succ_le h)).val.push (f ⟨j,h⟩))[v.val] = _
    rw [Vector.getElem_push]
    split
    · exact ih (Nat.le_of_succ_le h) ⟨v.val,by assumption⟩
    · exact congrArg f (Fin.ext (show j = v.val by omega))

theorem time_entries (f : Fin n → ℕ) (j : ℕ) (h : j ≤ n) :
    (entries f j h).time = 2*j+1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [entries,Code.time_bind,Code.time_pure,ih]
    omega

def build (d : Data (Fin n)) (X : Mask (Fin n)) : Code (Vector ℕ n) := do
  let r ← d.labels (d.walkNet zero X) (fun _ => 0)
  entries (fun v => if X v then 0 else r (orig v) + 1) n le_rfl

theorem build_get (d : Data (Fin n)) (X : Mask (Fin n)) (v : Fin n) :
    (build d X).val.get v =
      if X v then 0 else (d.labels (d.walkNet zero X) (fun _ => 0)).val (orig v) + 1 := by
  rw [build,Code.val_bind,entries_get]
  rfl

theorem mask_build (d : Data (Fin n)) (X : Mask (Fin n)) :
    mask (build d X).val = X := by
  funext v
  cases h : X v <;> simp [mask,build_get,h]

variable {d : Data (Fin n)} {X : Mask (Fin n)}

theorem time_build (hd : d.Valid) (X : Mask (Fin n)) :
    (build d X).time ≤ 160*d.vol := by
  have h := d.time_labels (d.walkNet zero X) (fun _ => 0)
  have hv : d.vs.length = n := hd.verts.length.trans (Fintype.card_fin n)
  rw [build,Code.time_bind,time_entries]
  unfold Data.vol at *
  omega

theorem small (hd : d.Valid) (X : Mask (Fin n)) (v : Fin n) :
    (build d X).val.get v ≤ 2*n+2 := by
  obtain ⟨r,hr⟩ := hd.labels (d.walkNet zero X) (fun _ => 0)
  have hs := r.small (orig v)
  rw [node_count,Fintype.card_fin] at hs
  rw [build_get,hr]
  split <;> omega

theorem good (hd : d.Valid) (hx : FVS d.rel (read X)) :
    Good d.es (build d X).val := by
  obtain ⟨r,hr⟩ := hd.labels (d.walkNet zero X) (fun _ => 0)
  intro u v he
  rw [build_get,build_get,hr]
  by_cases hu : X u = true
  · exact Or.inl (if_pos hu)
  by_cases hv : X v = true
  · exact Or.inr (Or.inl (if_pos hv))
  right; right
  rw [if_neg hu,if_neg hv]
  have live : d.live X u v := ⟨fun h => hu ((mem_read _ _).mp h),he,
    fun h => hv ((mem_read _ _).mp h)⟩
  have ha := r.anti (.single (d.step_arc zero X live))
  refine Nat.succ_lt_succ (lt_of_le_of_ne ha ?_)
  intro h
  obtain ⟨w,hw,hp⟩ := d.walk_orig zero X (r.tied h)
  cases hw
  exact hx u (Data.closed X live hp)

theorem good_iff (hd : d.Valid) (X : Mask (Fin n)) :
    Good d.es (build d X).val ↔ FVS d.rel (read X) := by
  refine ⟨fun h => ?_,good hd⟩
  have hs := sound h
  rw [mask_build] at hs
  exact hs

end DFVS.Indexed.Certificate
