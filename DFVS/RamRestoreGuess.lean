import DFVS.RamRestoreBase

/-!
# Compressing a known feedback vertex set by intersection guesses

The subset iterator retains the first answer in its accumulator. The
guard on each guess also gives a uniform time bound for the body of
the iterator when called on an arbitrary pair of masks.
-/
namespace DFVS.Indexed.Data
open Compression Finset

variable {V : Type} [DecidableEq V] (d : Data V)
  (f : Data V → Mask V → ℕ → Code (Option (Mask V)))

private def joinGuess (I : Mask V) : Option (Mask V) → Code (Option (Mask V))
  | none => pure none
  | some Y => do
    let X ← d.materialize (cup I Y)
    return some X

def tryGuess (W : Mask V) (j : ℕ) (I : Mask V) : Code (Option (Mask V)) := do
  let ok ← d.subset I W
  let n ← d.card I
  if ok = true ∧ n ≤ j then
    let R ← d.materialize (diff W I)
    let m ← d.card R
    if m = 0 then return some I
    let H ← d.isolate I
    let z ← f H R (j-n)
    d.joinGuess I z
  else return none

def saveFirst (W : Mask V) (j : ℕ) : Option (Mask V) → Mask V → Code (Option (Mask V))
  | some X, _ => pure (some X)
  | none, I => d.tryGuess f W j I

def compressKnown (W : Mask V) (j : ℕ) : Code (Option (Mask V)) :=
  d.subsets W (d.saveFirst f W j) none

private theorem saved (W : Mask V) (j : ℕ) (L : List (Mask V)) (X : Mask V) :
    L.foldl (fun a b => (d.saveFirst f W j a b).val) (some X) = some X := by
  induction L with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem saved_spec (W : Mask V) (j : ℕ) (L : List (Mask V)) :
    let z := L.foldl (fun a b => (d.saveFirst f W j a b).val) none
    (∀ X, z = some X → ∃ I ∈ L, (d.tryGuess f W j I).val = some X) ∧
    (z = none → ∀ I ∈ L, (d.tryGuess f W j I).val = none) := by
  induction L with
  | nil => simp
  | cons I L ih =>
    simp only [List.foldl_cons,show d.saveFirst f W j none I = d.tryGuess f W j I from rfl]
    cases e : (d.tryGuess f W j I).val with
    | none =>
      refine ⟨?_,?_⟩
      · intro X h
        obtain ⟨J,hJ,hx⟩ := ih.1 X h
        exact ⟨J,List.mem_cons_of_mem _ hJ,hx⟩
      intro he J hJ
      rcases List.mem_cons.mp hJ with rfl|hJ
      · exact e
      exact ih.2 he J hJ
    | some Y =>
      rw [saved]
      exact ⟨fun X he => ⟨I,List.mem_cons_self,e.trans he⟩,by simp⟩

variable [Fintype V] {d f} {W I : Mask V} {j k c : ℕ}

private theorem reduced (_hd : d.Valid) (hw : FVS d.rel (read W)) (hi : read I ⊆ read W) :
    FVS (d.isolate I).val.rel (read (diff W I)) := by
  rw [isolate_rel,read_diff]
  exact reduced_known hw hi

private theorem validGuess (hd : d.Valid) (hf : DataDisjoint c f)
    (hw : FVS d.rel (read W)) {X : Mask V} (hx : (d.tryGuess f W j I).val = some X) :
    (read X).card ≤ j ∧ FVS d.rel (read X) := by
  simp only [tryGuess,Code.val_bind,hd.card,hd.subset] at hx
  split at hx
  · rename_i hi
    have hr := reduced hd hw hi.1
    simp only [Code.val_bind,hd.card,hd.materialize] at hx
    split at hx
    · rename_i he
      change some I = some X at hx
      cases hx
      rw [isolate_rel,card_eq_zero.mp he,fvs_remove,union_empty] at hr
      exact ⟨hi.2,hr⟩
    rename_i he
    have hs := hf _ (hd.isolate I) _ hr (card_pos.mp (Nat.pos_of_ne_zero he)) (j-(read I).card)
    simp only [Code.val_bind] at hx
    cases hz : (f (d.isolate I).val (diff W I) (j-(read I).card)).val with
    | none => rw [hz,joinGuess,Code.val_pure] at hx; contradiction
    | some Y =>
      obtain ⟨hy,_,hY⟩ := hs.1 Y hz
      simp only [hz,joinGuess,Code.val_bind,Code.val_pure,hd.materialize,Option.some.injEq] at hx
      subst X
      rw [isolate_rel,fvs_remove] at hY
      rw [read_cup]
      exact ⟨(card_union_le _ _).trans (by omega),hY⟩
  rw [Code.val_pure] at hx
  contradiction

private theorem emptyGuess (hd : d.Valid) (hf : DataDisjoint c f)
    (hw : FVS d.rel (read W)) (hi : read I ⊆ read W) (hk : (read I).card ≤ j)
    (hn : (d.tryGuess f W j I).val = none) :
    ∀ Y : Finset V, Y.card ≤ j - (read I).card → Disjoint Y (read W \ read I) →
      ¬ FVS (remove d.rel (read I)) Y := by
  have hr := reduced hd hw hi
  simp only [tryGuess,Code.val_bind,hd.card,hd.materialize,hd.subset,if_pos (And.intro hi hk)] at hn
  split at hn
  · rw [Code.val_pure] at hn; contradiction
  rename_i he
  have hs := hf _ (hd.isolate I) _ hr (card_pos.mp (Nat.pos_of_ne_zero he)) (j-(read I).card)
  have hnone : (f (d.isolate I).val (diff W I) (j-(read I).card)).val = none := by
    simp only [Code.val_bind] at hn
    cases hz : (f (d.isolate I).val (diff W I) (j-(read I).card)).val with
    | none => rfl
    | some Y => simp only [hz,joinGuess,Code.val_bind,Code.val_pure,reduceCtorEq] at hn
  simpa only [read_diff,isolate_rel] using hs.2.1 hnone

theorem Valid.compress_correct (hd : d.Valid) (hf : DataDisjoint c f)
    (hw : FVS d.rel (read W)) (j : ℕ) :
    Correct d.rel j ⟨(d.compressKnown f W j).val.map read, (d.compressKnown f W j).time⟩ := by
  have hs := d.saved_spec f W j (d.seq W)
  simp only [Correct,compressKnown,hd.subsets]
  constructor
  · intro X hx
    obtain ⟨x,he,rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨I,_,hi⟩ := hs.1 x he
    exact validGuess hd hf hw hi
  intro hn X hx hX
  obtain ⟨B,hb,hk,Y,hy,hdis,hY⟩ := (intersection_iff (W := read W)).mp ⟨X,hx,hX⟩
  have hi : read (bits B) ⊆ read W := by simpa
  have hi' : (read (bits B)).card ≤ j := by simpa
  have he := hs.2 (Option.map_eq_none_iff.mp hn) (bits B) ((hd.mem_seq ..).mpr hi)
  have hc := emptyGuess hd hf hw hi hi' he
  rw [read_bits] at hc
  exact hc Y hy hdis hY

/-- A common exponential allowance for each disjoint call at every
trial budget j up to k. This number is never evaluated by the program. -/
def guessFactor (c k : ℕ) := 2^(k*logStar k + (2*c+1)*(k+1))

theorem guessFactor_pos (c k : ℕ) : 0 < guessFactor c k := by
  exact Nat.pow_pos (by decide)

private theorem exponent_le {a b : ℕ} (ha : a ≤ k+1) (hb : b ≤ k) :
    2^(b*logStar a + c*(a+b+1)) ≤ guessFactor c k := by
  apply Nat.pow_le_pow_right (by decide)
  have h₁ := Nat.mul_le_mul hb ((logStar_mono ha).trans (logStar_succ k))
  have h₂ := Nat.mul_le_mul_left c (by omega : a+b+1 ≤ 2*(k+1))
  apply (Nat.add_le_add h₁ h₂).trans
  nlinarith

omit [Fintype V] in
private theorem join_time (d : Data V) (I : Mask V) (z : Option (Mask V)) :
    (d.joinGuess I z).time ≤ 2*d.vs.length+3 := by
  cases z <;> simp [joinGuess]

private theorem guess_time (hd : d.Valid) (hf : DataDisjoint c f)
    (hw : FVS d.rel (read W)) (hs : (read W).card ≤ k+1) (hj : j ≤ k)
    (I : Mask V) : (d.tryGuess f W j I).time ≤ 24*(guessFactor c k*d.vol) := by
  have hv := Nat.le_mul_of_pos_left d.vol (guessFactor_pos c k)
  have hn : d.vs.length + d.es.length + 1 = d.vol := rfl
  simp only [tryGuess,Code.time_bind,time_card,time_subset,hd.subset,hd.card]
  split
  · rename_i hi
    have hr := reduced hd hw hi.1
    simp only [Code.time_bind,hd.materialize,time_materialize,time_card,hd.card]
    split
    · rw [Code.time_pure]; omega
    rename_i he
    have ht := (hf _ (hd.isolate I) _ hr (card_pos.mp (Nat.pos_of_ne_zero he))
      (j-(read I).card)).2.2
    have h₁ : (read (diff W I)).card ≤ k+1 := by
      rw [read_diff]
      exact (card_le_card sdiff_subset).trans hs
    have h₂ := exponent_le (c := c) h₁ ((Nat.sub_le j (read I).card).trans hj)
    have h₃ := ht.trans (Nat.mul_le_mul h₂ (d.isolate_vol I))
    have h₄ := join_time d I (f (d.isolate I).val (diff W I) (j-(read I).card)).val
    simp only [Code.time_bind,time_isolate]
    omega
  rw [Code.time_pure]
  omega

def roundFactor (c k : ℕ) := 2^(k+1)*guessFactor c k

theorem roundFactor_pos (c k : ℕ) : 0 < roundFactor c k :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (guessFactor_pos c k)

theorem Valid.compress_time (hd : d.Valid) (hf : DataDisjoint c f)
    (hw : FVS d.rel (read W)) (hs : (read W).card ≤ k+1) (hj : j ≤ k) :
    (d.compressKnown f W j).time ≤ 32*(roundFactor c k*d.vol) := by
  have hv := Nat.le_mul_of_pos_left d.vol (guessFactor_pos c k)
  have hn : d.vs.length + d.es.length + 1 = d.vol := rfl
  have hb (z : Option (Mask V)) (I : Mask V) :
      (d.saveFirst f W j z I).time ≤ 24*(guessFactor c k*d.vol) := by
    cases z with
    | none => exact guess_time hd hf hw hs hj I
    | some X => rw [saveFirst,Code.time_pure]; omega
  refine (d.time_subsets _ _ _ hb).trans ?_
  rw [hd.card]
  have h₁ : 24*(guessFactor c k*d.vol)+(2*d.vs.length+3) ≤ 32*(guessFactor c k*d.vol) := by omega
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs) h₁).trans_eq (by
    unfold roundFactor
    ring)

end DFVS.Indexed.Data
