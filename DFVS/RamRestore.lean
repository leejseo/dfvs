import DFVS.RamRestoreGuess

/-!
# Iterative compression on indexed graphs

Isolate the vertices of the supplied feedback vertex set and restore
them in reverse list order. Each insertion adds at most one vertex to
the current solution. Compress only when it would exceed the trial
budget. Trying budgets in increasing order recovers a minimum solution.
-/

namespace DFVS.Indexed.Data
open Compression Finset

variable {V : Type} [DecidableEq V] (d : Data V)
  (f : Data V → Mask V → ℕ → Code (Option (Mask V)))

def restoreOne (j : ℕ) (v : V) (X : Mask V) : Code (Option (Mask V)) := do
  let W ← d.materialize (cup (single v) X)
  let n ← d.card W
  if n ≤ j then return some W
  d.compressKnown f W j

def restoreList (d : Data V) (f : Data V → Mask V → ℕ → Code (Option (Mask V))) (j : ℕ) : List V → Code (Option (Mask V))
  | [] => pure (some zero)
  | v :: L => do
    let H ← d.isolate (single v)
    let z ← restoreList H f j L
    match z with
    | none => return none
    | some X => d.restoreOne f j v X

def tryBudgets (L : List V) : ℕ → Code (Option (Mask V))
  | 0 => d.restoreList f 0 L
  | j+1 => do
    let z ← tryBudgets L j
    match z with
    | none => d.restoreList f (j+1) L
    | some X => return some X

def restore (W : Mask V) (k : ℕ) : Code (Option (Mask V)) := do
  let L ← d.list W
  d.tryBudgets f L k

variable [Fintype V] {d f} {W X : Mask V} {j k c : ℕ} {L : List V} {v : V}

private abbrev result (p : Code (Option (Mask V))) : Run V := ⟨p.val.map read,p.time⟩

private theorem plus_vertex (hx : FVS (d.isolate (single v)).val.rel (read X)) :
    FVS d.rel (read (cup (single v) X)) := by
  rw [isolate_rel,fvs_remove] at hx
  rwa [read_cup]

theorem Valid.restoreOne_correct (hd : d.Valid) (hf : DataDisjoint c f)
    (hx : FVS (d.isolate (single v)).val.rel (read X)) (j : ℕ) :
    Correct d.rel j (result (d.restoreOne f j v X)) := by
  have hw := plus_vertex hx
  simp only [Correct,restoreOne,Code.val_bind,hd.materialize,hd.card]
  split
  · rename_i hs
    refine ⟨?_,by simp⟩
    intro Y he
    cases he
    exact ⟨hs,hw⟩
  exact hd.compress_correct hf hw j

private theorem tail_known (hw : FVS d.rel (v::L).toFinset) :
    FVS (d.isolate (single v)).val.rel L.toFinset := by
  rw [List.toFinset_cons] at hw
  rwa [isolate_rel,fvs_remove,read_single,singleton_union]

theorem Valid.restoreList_correct (hd : d.Valid) (hf : DataDisjoint c f)
    (hw : FVS d.rel L.toFinset) (j : ℕ) :
    Correct d.rel j (result (d.restoreList f j L)) := by
  induction L generalizing d with
  | nil =>
    rw [List.toFinset_nil] at hw
    simp [Correct,restoreList,hw]
  | cons v L ih =>
    have hr := ih (hd.isolate (single v)) (tail_known hw)
    simp only [Correct,restoreList,Code.val_bind]
    cases he : ((d.isolate (single v)).val.restoreList f j L).val with
    | none =>
      refine ⟨by simp,?_⟩
      intro _ Y hy hY
      apply hr.2 (by simp only [he,Option.map_none]) Y hy
      rw [isolate_rel,fvs_remove]
      exact hY.mono subset_union_right
    | some X =>
      have hx := hr.1 (read X) (by simp only [he,Option.map_some])
      exact hd.restoreOne_correct hf hx.2 j

theorem Valid.tryBudgets_min (hd : d.Valid) (hf : DataDisjoint c f)
    (hw : FVS d.rel L.toFinset) (k : ℕ) :
    Minimum d.rel k (result (d.tryBudgets f L k)) := by
  induction k with
  | zero =>
    have hc := hd.restoreList_correct hf hw 0
    exact ⟨hc,fun X he Y _ => (hc.1 X he).1.trans (Nat.zero_le _)⟩
  | succ k ih =>
    simp only [Minimum,Correct,tryBudgets,Code.val_bind]
    cases he : (d.tryBudgets f L k).val with
    | none =>
      have hc := hd.restoreList_correct hf hw (k+1)
      refine ⟨hc,?_⟩
      intro X hx Y hy
      have hn : ¬ Y.card ≤ k := fun hle => ih.1.2
        (by simp only [he,Option.map_none]) Y hle hy
      exact (hc.1 X hx).1.trans (Nat.lt_of_not_ge hn)
    | some X =>
      have he' : (result (d.tryBudgets f L k)).out = some (read X) := by
        simp only [he,Option.map_some]
      obtain ⟨hs,hx⟩ := ih.1.1 _ he'
      refine ⟨⟨?_,by simp⟩,?_⟩
      · intro Y hY; cases hY
        exact ⟨hs.trans (Nat.le_succ k),hx⟩
      intro Y hY; cases hY
      exact ih.2 _ he'

private theorem one_time (hd : d.Valid) (hf : DataDisjoint c f)
    (hx : FVS (d.isolate (single v)).val.rel (read X)) (hs : (read X).card ≤ j)
    (hj : j ≤ k) :
    (d.restoreOne f j v X).time ≤ 38*(roundFactor c k*d.vol) := by
  have hw : (read (cup (single v) X)).card ≤ k+1 := by
    rw [read_cup,read_single,singleton_union]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (hs.trans hj))
  have hc := hd.compress_time hf (plus_vertex hx) hw hj
  have hv := Nat.le_mul_of_pos_left d.vol (roundFactor_pos c k)
  have hn : d.vs.length + d.es.length + 1 = d.vol := rfl
  simp only [restoreOne,Code.time_bind,time_materialize,hd.materialize,time_card]
  split
  · rw [Code.time_pure]; omega
  omega

private theorem list_time (hd : d.Valid) (hf : DataDisjoint c f)
    (hw : FVS d.rel L.toFinset) (hj : j ≤ k) :
    (d.restoreList f j L).time ≤ (L.length+1)*(48*(roundFactor c k*d.vol)) := by
  induction L generalizing d with
  | nil =>
    rw [restoreList,Code.time_pure]
    have hv := Nat.le_mul_of_pos_left d.vol (roundFactor_pos c k)
    have hn : 0 < d.vol := Nat.succ_pos _
    simp only [List.length_nil,zero_add,one_mul]
    omega
  | cons v L ih =>
    have h₁ := hd.isolate (single v)
    have h₂ := tail_known hw
    have hr := h₁.restoreList_correct hf h₂ j
    have ht := (ih h₁ h₂).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (d.isolate_vol (single v)))))
    have hv := Nat.le_mul_of_pos_left d.vol (roundFactor_pos c k)
    have hn : d.vs.length + d.es.length + 1 = d.vol := rfl
    simp only [restoreList,Code.time_bind,time_isolate,List.length_cons]
    rw [Nat.succ_mul (L.length+1)]
    cases he : ((d.isolate (single v)).val.restoreList f j L).val with
    | none =>
      simp only [Code.time_pure]
      omega
    | some X =>
      have hx := hr.1 (read X) (by simp only [he,Option.map_some])
      have hc := one_time hd hf hx.2 hx.1 hj
      dsimp only
      omega

private theorem budgets_time (hd : d.Valid) (hf : DataDisjoint c f)
    (hw : FVS d.rel L.toFinset) (hj : j ≤ k) :
    (d.tryBudgets f L j).time ≤ (j+1)*((L.length+1)*(52*(roundFactor c k*d.vol))) := by
  have hv := Nat.le_mul_of_pos_left d.vol (roundFactor_pos c k)
  have hn : 0 < d.vol := Nat.succ_pos _
  have hm : roundFactor c k*d.vol ≤ (L.length+1)*(roundFactor c k*d.vol) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  induction j with
  | zero =>
    rw [tryBudgets,zero_add,one_mul]
    exact (list_time hd hf hw hj).trans (Nat.mul_le_mul_left _ (by omega))
  | succ j ih =>
    have h₁ := ih (by omega)
    have h₂ := list_time hd hf hw hj
    have h₃ : (L.length+1)*(48*(roundFactor c k*d.vol)) + 2 ≤
        (L.length+1)*(52*(roundFactor c k*d.vol)) := by
      rw [mul_left_comm _ 48,mul_left_comm _ 52]
      omega
    simp only [tryBudgets,Code.time_bind]
    rw [Nat.succ_mul (j+1)]
    split
    · omega
    · rw [Code.time_pure]; omega

private theorem factor_le (k c : ℕ) :
    (k+1)*64*roundFactor c k ≤ 2^(k*logStar k + (2*c+30)*(k+1)) := by
  have hb : k+1 ≤ 2^k := Nat.lt_two_pow_self
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)) ?_
  rw [show (64 : ℕ) = 2^6 by decide,roundFactor,guessFactor,
    ← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

/-- The actual indexed program supplies both the answer and the time.
The known solution may be arbitrarily large, including the empty set. -/
theorem Valid.restore_spec (hd : d.Valid) (hf : DataDisjoint c f)
    (hw : FVS d.rel (read W)) (k : ℕ) :
    Minimum d.rel k ⟨(d.restore f W k).val.map read,(d.restore f W k).time⟩ ∧
      (d.restore f W k).time ≤
        2^(k*logStar k + (2*c+30)*(k+1))*((read W).card+1)*d.vol := by
  have hL : FVS d.rel (d.list W).val.toFinset := by rwa [hd.list]
  constructor
  · simp only [Minimum,Correct,restore,Code.val_bind]
    exact hd.tryBudgets_min hf hL k
  have hlen : (d.list W).val.length = (read W).card := by
    rw [val_list,← val_card,hd.card]
  have ht := budgets_time hd hf hL (le_refl k)
  rw [hlen] at ht
  have hv := Nat.le_mul_of_pos_left d.vol (roundFactor_pos c k)
  have hn : d.vs.length + d.es.length + 1 = d.vol := rfl
  let M := (k+1)*(((read W).card+1)*(roundFactor c k*d.vol))
  have hM : d.vol ≤ M := hv.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₁ : (d.tryBudgets f (d.list W).val k).time ≤ 52*M :=
    ht.trans_eq (by unfold M; ring)
  refine le_trans (b := 64*M) ?_ ?_
  · rw [restore,Code.time_bind,time_list]
    omega
  exact le_trans (by unfold M; exact le_of_eq (by ring)) (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (factor_le k c)))

end DFVS.Indexed.Data
