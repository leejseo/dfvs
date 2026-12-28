import DFVS.RamPool

/-! # Subsets of a prescribed size and assignments of their labels

The rank of a vertex is the length of the suffix following it in the
filtered input list. The list has no repetitions. A single backward scan
therefore suffices to install the ranks, including when the subset is empty.
-/
namespace DFVS.Indexed.Data
open Finset Function
variable {V : Type} [DecidableEq V] (d : Data V)

def hasSize (k : ℕ) (X : Mask V) : Code Bool := do
  let m ← d.card X
  return decide (m = k)

def thin (S : Mask V) (n k j : ℕ) : Code (Mask V) := do
  let m ← d.card S
  if m ≤ n then d.select S (d.hasSize k) j else return zero

omit [DecidableEq V] in
theorem hasSize_time (k : ℕ) (X : Mask V) :
    (d.hasSize k X).time = 2*d.vs.length+3 := by simp [hasSize]

theorem thin_time (S : Mask V) (n k j : ℕ) :
    (d.thin S n k j).time ≤ 2^(n+5)*d.vol := by
  have hv := d.unit_cost n
  rw [pow_add,mul_right_comm]
  simp only [thin,Code.time_bind,time_card]
  split
  next hm =>
    have ht := d.time_select S (d.hasSize k) j _ (fun x => (d.hasSize_time k x).le)
    have hy := ht.trans (Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
      (show 2*d.vs.length+3+2+(2*d.vs.length+3) ≤ 8*d.vol by unfold vol; omega)) 2)
    rw [← mul_assoc,mul_right_comm] at hy
    unfold vol at *
    omega
  · rw [Code.time_pure]; unfold vol at *; omega

def rankStep (v : V) (r : ℕ × (V → ℕ)) : ℕ × (V → ℕ) :=
  (r.1+1,update r.2 v r.1)

def ranks (L : List V) := L.foldr rankStep (0,fun _ => 0)

theorem ranks_count (L : List V) : (ranks L).1 = L.length := by
  induction L with
  | nil => rfl
  | cons u us ih => exact congrArg Nat.succ ih

theorem ranks_key {L : List V} (hn : L.Nodup) (v : V) (hv : v ∈ L) :
    ∃ k : Fin L.length, (ranks L).2 v = k.val ∧ L.reverse[k.val] = v := by
  induction L with
  | nil => contradiction
  | cons u us ih =>
    have he : (ranks (u::us)).2 = update (ranks us).2 u us.length := by
      rw [← ranks_count us]; rfl
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hv with rfl|hv
    · refine ⟨⟨us.length,by simp⟩,by simp [he],?_⟩
      simp
    · obtain ⟨k,hk,hv'⟩ := ih hu hv
      have hne : v ≠ u := fun h => hn (h ▸ hv)
      exact ⟨⟨k.val,by simp⟩,by rw [he,update_of_ne hne,hk],
        by simp only [List.reverse_cons]; rw [List.getElem_append_left (by simp)]; exact hv'⟩

def color (S : Mask V) (a n : ℕ) {m : ℕ} (f : Fin n → Fin m) :
    Code (ℕ → Mask V) := do
  let L ← d.list S
  let z ← Code.back rankStep (0,fun _ => 0) L
  return fun j v => S v && (if hk : z.2 v < n then decide (a+(f ⟨_,hk⟩).val = j) else false)

theorem color_time (S : Mask V) (a n : ℕ) {m : ℕ} (f : Fin n → Fin m) :
    (d.color S a n f).time ≤ 6*d.vol := by
  simp only [color,Code.time_bind,Code.time_pure,Code.time_back,time_list,val_list]
  have := List.length_filter_le S d.vs
  unfold vol
  omega

variable {d} [Fintype V]

theorem Valid.thin_exists (hd : d.Valid) {S : Mask V} {n k : ℕ} {B : Finset V}
    (hs : (read S).card ≤ n) (hb : B ⊆ read S) (hk : B.card = k) :
    ∃ j : Fin ((read S).card.choose k), read (d.thin S n k j.val).val = B := by
  have he : d.family S (d.hasSize k) = (read S).powersetCard k := by
    ext A
    rw [← read_bits A,hd.mem_family,mem_powersetCard]
    simp only [hasSize,Code.val_bind,Code.val_pure,decide_eq_true_eq,hd.card]
  have hm : B ∈ d.family S (d.hasSize k) := he.symm ▸ mem_powersetCard.mpr ⟨hb,hk⟩
  obtain ⟨j,hj⟩ := hd.select_exists hm (show (d.family S (d.hasSize k)).card ≤
      (read S).card.choose k by rw [he,card_powersetCard])
  exact ⟨j,by simpa only [thin,Code.val_bind,hd.card,if_pos hs] using hj⟩

theorem Valid.color_exists (hd : d.Valid) {S : Mask V} {a n m : ℕ} (ρ : V → ℕ)
    (hc : (read S).card = n) (hf : ∀ v ∈ read S, a ≤ ρ v ∧ ρ v < a+m) :
    ∃ f : Fin n → Fin m, ∀ j, read ((d.color S a n f).val j) = (read S).filter (fun v => ρ v = j) := by
  let L := (d.list S).val
  have hn : L.Nodup := by unfold L; rw [val_list]; exact hd.verts.nodup.filter _
  have hs : L.toFinset = read S := hd.list S
  have he : L.length = n := by rw [← List.toFinset_card_of_nodup hn,hs,hc]
  clear hc
  subst n
  let g (k : Fin L.length) := L.reverse[k.val]
  have hg (k) : g k ∈ read S := by
    rw [← hs,List.mem_toFinset,← List.mem_reverse]
    exact List.getElem_mem _
  let f (k : Fin L.length) : Fin m := ⟨ρ (g k)-a,by have := hf (g k) (hg k); omega⟩
  refine ⟨f,fun j => ?_⟩
  ext v
  rw [mem_filter,mem_read]
  simp only [color,Code.val_bind,Code.val_back,Code.val_pure]
  change (S v && (if hk : (ranks L).2 v < L.length then
    decide (a + (f ⟨_,hk⟩).val = j) else false)) = true ↔ _
  by_cases hv : v ∈ read S
  · obtain ⟨k,hk,hv'⟩ := ranks_key hn v (by rw [← List.mem_toFinset,hs]; exact hv)
    have hgk : g k = v := hv'
    have eq : a + (f k).val = ρ v := by
      change a + (ρ (g k)-a) = _
      rw [hgk,Nat.add_sub_of_le (hf v hv).1]
    simp only [Bool.and_eq_true,← mem_read S v,hv,true_and,hk,dif_pos k.isLt,Fin.eta,
      decide_eq_true_eq,eq]
  · simp only [Bool.and_eq_true,← mem_read S v,hv,false_and]

end DFVS.Indexed.Data
