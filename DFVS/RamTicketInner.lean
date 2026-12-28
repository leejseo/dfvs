import DFVS.RamTicketRows

/-!
# A nested program for one profile

Each loop first computes its own radix. Step instructions in the table
loops write one selected value at a time to the bank of choices. The
program uses the supplied profile vectors and the cached hierarchy data.
-/
namespace DFVS.RamTicket
open Indexed Finset
variable {h b : ℕ}

private def unitCost (h : ℕ) := 64*(h+1)
private def tabCost (h t : ℕ) := h*(t+3)+unitCost h+3

private theorem tab_spec {ι : Type} [LinearOrder ι] [Fintype ι]
    {T : ι → Type} {g : ∀ i, Gen (T i)} {e : ∀ i, Index (T i)} {t : ℕ}
    (hg : ∀ i, Spec (g i) (e i).order t) (keys : Code (List ι))
    (hk : keys.val = (univ : Finset ι).sort (· ≤ ·)) (ht : keys.time ≤ unitCost h)
    (hi : Fintype.card ι ≤ h) :
    Spec (Gen.table g keys hk) (Index.table e).order (tabCost h t) := by
  apply (Gen.table_spec hg keys hk ht).relax
  have := Nat.mul_le_mul_right (t+3) hi
  unfold tabCost
  omega

namespace Meta
variable {p : Profile h b} (d : Meta p)

def maskRadix (i : ℕ) : Code ℕ := do
  let n ← d.cnt i
  let k ← d.cnt (i+1)
  chooseAt n k

theorem maskRadix_val (i : ℕ) :
    (d.maskRadix i).val = (p.count i).choose (p.count (i+1)) := by
  simp only [maskRadix,Code.val_bind,cnt_val,chooseAt_val]

def maskLoops : Gen p.Masks :=
  Gen.table (fun i : ↥(range (levels p.H - 1)) => Gen.radix (d.maskRadix i) (d.maskRadix_val i))
    (fromZero (d.L-1) (congrArg (· - 1) d.levels_eq)) (fromZero_val _ _)

theorem maskLoops_spec : Spec d.maskLoops (masks p).order (tabCost h (unitCost h)) := by
  have hl := level_bound p
  apply tab_spec
  · intro i
    have hm := mem_range.mp i.property
    have ha : p.count (i.val+1) ≤ p.count i := anchor_antitone _ _ _ (Nat.le_succ _)
    apply Spec.relax (Gen.prepared_spec _ _ _ _ (Nat.choose_pos ha) le_rfl)
    simp only [maskRadix,Code.time_bind,cnt_val,chooseAt_time,unitCost]
    have := mask_size p (i.val+1)
    have := d.cnt_time i (by omega)
    have := d.cnt_time (i.val+1) (by omega)
    omega
  · rw [fromZero_time,d.levels_eq,unitCost]; omega
  · rw [Fintype.card_coe,card_range]; omega

def cutRadix (j : ℕ) : Code ℕ := do
  let z ← d.del j
  return power (2*z)

theorem cutRadix_val (j : ℕ) : (d.cutRadix j).val = 4^p.z j := by
  simp only [cutRadix,Code.val_bind,del_val,Code.val_pure,power_eq,pow_mul]
  rfl

def cutLoops : Gen p.Cuts :=
  Gen.table (fun j : ↥(Icc 1 p.H) => Gen.radix (d.cutRadix j) (d.cutRadix_val j))
    (fromOne p.H) (fromOne_val _)

theorem cutLoops_spec : Spec d.cutLoops (cuts p).order (tabCost h (unitCost h)) := by
  have hl := p.ht
  apply tab_spec
  · intro j
    apply Spec.relax (Gen.radix_spec _ _ (Nat.pow_pos (by decide : 0 < 4)) le_rfl)
    simp only [cutRadix,del,Code.time_bind,Code.time_pure,Code.time_ret,unitCost]
    omega
  · rw [fromOne_time,unitCost]; omega
  · rw [Fintype.card_coe,Nat.card_Icc]; omega

def optionRadix (i a : ℕ) : Code ℕ :=
  if a = 1 then .ret 1 else do
    let k ← d.budget i a
    let s ← d.width i a
    let u ← chooseAt (2*(k+s)) s
    return min (power (3*(k+s))) (power (k+s+1)*u)

theorem optionRadix_val (i a : ℕ) : (d.optionRadix i a).val = p.optionsAt i a := by
  simp only [optionRadix,Profile.optionsAt]
  split
  · rfl
  · simp only [Code.val_bind,Code.val_pure,budget_val,width_val,chooseAt_val,power_eq,
      pow_mul,cap]
    rfl

private theorem options_pos (p : Profile h b) (i a : ℕ) : 0 < p.optionsAt i a := by
  unfold Profile.optionsAt
  split
  · exact Nat.zero_lt_one
  · exact lt_min (Nat.pow_pos (by decide))
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.choose_pos (by omega)))

/-- Unfold the table builder here and fully apply the option generator
in splitLoop. This keeps the mathematical radix and width out of the
compiled closure arguments. The loops receive both from Code instead. -/
private def slotLoop (i a : ℕ) : Gen (Fin (p.sizeAt i a) → Fin (period (i+1))) :=
  Gen.load (finKeys (d.width i a) (d.width_val _ _)) fun L =>
    have he := L.property.trans (finKeys_val _ _)
    Gen.map (Gen.cells (fun _ => Gen.radix (periodAt (i+1)) (periodAt_val _))
        L.val (he.symm ▸ sort_nodup _ _))
      (Index.allCells L.val (fun j => by rw [he]; simp))

def splitLoop (i a : ℕ) : Gen (p.Split i a) :=
  Gen.pair (fun visit z => Gen.radix (d.optionRadix i a) (d.optionRadix_val i a) visit z)
    (d.slotLoop i a)

private def splitCost (h : ℕ) := unitCost h + tabCost h (unitCost h) + 2

theorem splitLoop_spec (i : ℕ) (hi : i+1 ≤ h) (a : ↥(starts p.H p.r (i+1))) :
    Spec (d.splitLoop i a) (split p i a).order (splitCost h) := by
  rw [split,Index.order_pair]
  have hs := size_bound p i a
  have hw := d.width_time i a (by omega)
  have hb := d.budget_time i a (by omega)
  apply Gen.pair_spec
  · unfold options
    apply Spec.relax (Gen.prepared_spec _ _ _ _ (options_pos p i a) le_rfl)
    simp only [optionRadix,unitCost]
    split <;> simp only [Code.time_ret,Code.time_bind,Code.time_pure,width_val,chooseAt_time] <;> omega
  · change Spec (Gen.table (fun _ => Gen.radix (periodAt (i+1)) (periodAt_val _))
      (finKeys (d.width i a) (d.width_val _ _)) (finKeys_val _ _)) _ _
    apply tab_spec
    · intro j
      apply Spec.relax (Gen.radix_spec _ _ (period_pos _) le_rfl)
      rw [periodAt_time,unitCost]
      omega
    · rw [finKeys_time,unitCost]
      omega
    · rw [Fintype.card_fin]
      exact hs

def rowLoop (i : ℕ) : Gen ((a : ↥(starts p.H p.r (i+1))) → p.Split i a) :=
  Gen.table (fun a : ↥(starts p.H p.r (i+1)) => d.splitLoop i a) (d.rowKeys (i+1)) (d.rowKeys_val _)

theorem rowLoop_spec (i : ℕ) (hi : i+1 ≤ h) :
    Spec (d.rowLoop i) (Index.table (fun a : ↥(starts p.H p.r (i+1)) => split p i a)).order
      (tabCost h (splitCost h)) := by
  apply tab_spec (d.splitLoop_spec i hi)
  · have := p.ht
    rw [rowKeys_time,unitCost]
    omega
  · rw [Fintype.card_coe]
    exact (card_filter_le _ _).trans (by simpa using p.ht)

def planLoops : Gen p.Plan :=
  Gen.table (fun i : ↥(range (levels p.H)) => d.rowLoop i) (fromZero d.L d.levels_eq) (fromZero_val _ _)

theorem planLoops_spec :
    Spec d.planLoops (plan p).order (tabCost h (tabCost h (splitCost h))) := by
  have hl := level_bound p
  apply tab_spec
  · exact fun i => d.rowLoop_spec i ((mem_range.mp i.property).trans_le hl)
  · rw [fromZero_time,d.levels_eq,unitCost]
    omega
  · rw [Fintype.card_coe,card_range]
    exact hl

def loops : Gen p.Ticket :=
  Gen.pair d.maskLoops (Gen.pair d.cutLoops d.planLoops)

theorem loops_spec : Spec d.loops (ticket p).order (1024*(h+1)^4) := by
  rw [ticket,Index.order_pair,Index.order_pair]
  apply (Gen.pair_spec d.maskLoops_spec (Gen.pair_spec d.cutLoops_spec d.planLoops_spec)).relax
  unfold splitCost tabCost unitCost
  ring_nf
  omega

end Meta

def tickets (p : Profile h b) : Gen p.Ticket := fun visit s => do
  let d ← prepare p
  d.loops visit s

theorem tickets_spec (p : Profile h b) :
    Spec (tickets p) (ticket p).order (2^(12*(h+b+1))) := by
  have hg := (prepare p).val.loops_spec
  constructor
  · exact hg.pos
  · intro α v s
    rw [tickets,Code.val_bind]
    exact hg.val _ _
  · intro α v s C hc
    rw [tickets,Code.time_bind]
    have ht := hg.time v s hc
    have hu := Nat.le_mul_of_pos_left ((prepare p).time+1) hg.pos
    have hp := prepare_time p
    have h₁ : 1024*(h+1)^4 ≤ 2^(10*(h+b+1)) := by
      refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show h+1 ≤ 2^h from Nat.lt_two_pow_self) 4)).trans ?_
      rw [show 1024 = 2^10 by decide,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h₂ : 2^(10*(h+b+1)+2) ≤ 2^(12*(h+b+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add 2 _ 2] at h₂
    have h₃ := Nat.one_le_pow (10*(h+b+1)) 2 (by decide)
    have he : C+1024*(h+1)^4 + ((prepare p).time+1) ≤ C+2^(12*(h+b+1)) := by omega
    refine le_trans ?_ (Nat.mul_le_mul_left _ he)
    rw [mul_add _ _ ((prepare p).time+1)]
    omega

end DFVS.RamTicket
