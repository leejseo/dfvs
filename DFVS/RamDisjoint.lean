import DFVS.RamFaithful
import DFVS.RamWalkTime
import DFVS.RamTicketProgram
import DFVS.RamRestoreBase

/-!
# Disjoint feedback vertex sets by the streamed search

We keep the first successful deletion mask. All other tickets are
generated in the same order, but the callback immediately returns
when the accumulator is already full.
-/
namespace DFVS.Indexed.Data
open RamTicket Finset
variable {V : Type} [DecidableEq V] [Fintype V] {h b : ℕ}
variable (d : Data V) (W : Mask V)

def checkSet (b : ℕ) (X : Mask V) : Code (Option (Mask V)) := do
  let n ← d.card X
  let ok ← d.subset X (diff one W)
  let v ← d.pivot X
  if n ≤ b ∧ ok ∧ v.isNone then return some X else return none

def visit (a : Option (Mask V)) (q : Branch h b) : Code (Option (Mask V)) := do
  match a with
  | some _ => return a
  | none =>
    let t ← prepare q.1
    let x ← d.run t W q.2
    d.checkSet W b x.1

def disjoint (b : ℕ) : Code (Option (Mask V)) := do
  let n ← d.card W
  program n b (d.visit W) none

def GoodSet (b : ℕ) (X : Mask V) :=
  (read X).card ≤ b ∧ Disjoint (read X) (read W) ∧ FVS d.rel (read X)

variable {d W}
theorem Valid.checkSet (hd : d.Valid) (W X : Mask V) (b : ℕ) :
    (d.checkSet W b X).val = @ite _ (d.GoodSet W b X) (Classical.propDecidable _) (some X) none := by
  classical
  have he : (d.subset X (diff one W)).val = true ↔ Disjoint (read X) (read W) := by
    rw [hd.subset,read_diff,read_one,disjoint_left]
    exact ⟨fun h x hx => (mem_sdiff.mp (h hx)).2,
      fun h x hx => mem_sdiff.mpr ⟨mem_univ _,h hx⟩⟩
  simp only [Data.checkSet,Code.val_bind,hd.card]
  split
  next h =>
    have hx : d.GoodSet W b X := ⟨h.1,he.mp h.2.1,(hd.pivot X).1.mp
      (Option.isNone_iff_eq_none.mp h.2.2)⟩
    simp [hx]
  next h =>
    have hx : ¬d.GoodSet W b X := fun g => h ⟨g.1,he.mpr g.2.1,
      Option.isNone_iff_eq_none.mpr ((hd.pivot X).1.mpr g.2.2)⟩
    simp [hx]

theorem checkSet_time (d : Data V) (W X : Mask V) (b : ℕ) :
    (d.checkSet W b X).time ≤ 144*d.vol := by
  have := d.time_pivot X
  simp only [checkSet,Code.time_bind,time_card,time_subset]
  split <;> rw [Code.time_pure] <;> unfold vol at * <;> omega

def proposal (d : Data V) (W : Mask V) (q : Branch h b) :=
  (d.run (prepare q.1).val W q.2).val.1

theorem Valid.visit_time (hd : d.Valid) (W : Mask V) (hh : 0 < h)
    (a : Option (Mask V)) (q : Branch h b) :
    (d.visit W a q).time ≤ 2^(10*(h+b)+21)*d.vol := by
  cases a with
  | some X => exact d.vol_pos.trans_le (d.unit_cost _)
  | none =>
    simp only [visit,Code.time_bind]
    have hv := d.unit_cost (10*(h+b))
    have ht := ((prepare_time q.1).trans (Nat.le_mul_of_pos_right _ d.vol_pos)).trans
      (d.small (show 10*(h+b+1) ≤ 10*(h+b)+10 by omega))
    have hr := (run_time hd (prepare q.1).val W q.2 hh).trans
      (d.small (show 7*(h+b)+19 ≤ 10*(h+b)+19 by omega))
    have hx := d.checkSet_time W (d.run (prepare q.1).val W q.2).val.1 b
    rw [pow_add 2 (10*(h+b)) 10,mul_right_comm] at ht
    rw [pow_add 2 (10*(h+b)) 19,mul_right_comm] at hr
    rw [pow_add,mul_right_comm]
    have := d.vol_pos
    omega

theorem Valid.fold_spec (hd : d.Valid) (W : Mask V) (l : List (Branch h b))
    (a : Option (Mask V)) (ha : ∀ X, a = some X → d.GoodSet W b X) :
    let z := l.foldl (fun x q => (d.visit W x q).val) a
    (∀ X, z = some X → d.GoodSet W b X) ∧
    (z = none → a = none ∧ ∀ q ∈ l, ¬d.GoodSet W b (d.proposal W q)) := by
  classical
  induction l generalizing a with
  | nil => exact ⟨ha,fun e => ⟨e,by simp⟩⟩
  | cons q l ih =>
    let r := (d.visit W a q).val
    have hr : (∀ X, r = some X → d.GoodSet W b X) ∧
        (r = none → a = none ∧ ¬d.GoodSet W b (d.proposal W q)) := by
      cases a with
      | some X => exact ⟨ha,by simp [r,visit]⟩
      | none =>
        simp only [r,proposal,visit,Code.val_bind,hd.checkSet]
        split <;> simp_all
    obtain ⟨yes,no⟩ := ih r hr.1
    refine ⟨yes,fun hf => ?_⟩
    obtain ⟨hn,hg⟩ := no hf
    obtain ⟨hm,hb⟩ := hr.2 hn
    exact ⟨hm,fun t ht => (List.mem_cons.mp ht).elim (fun he => he.symm ▸ hb) (hg t)⟩

theorem Valid.disjoint_time (hd : d.Valid) (hn : (read W).Nonempty) (b : ℕ) :
    (d.disjoint W b).time ≤ 2^(b*logStar (read W).card + 104*((read W).card+b+1))*d.vol := by
  simp only [Data.disjoint,Code.time_bind,time_card]; rw [hd.card W]
  let h := (read W).card
  let e := b*logStar h+100*(h+b+1)
  have ht := program_time (d.visit W) none (hd.visit_time W (card_pos.mpr hn) (b := b))
  have hp := Nat.mul_le_mul_right (2^(10*(h+b)+21)*d.vol) (schedule_sharp h b)
  rw [← mul_assoc (2^_) (2^_) d.vol,← pow_add] at hp
  have hx := hp.trans (d.small (show b*logStar h + 24*(h+b) + (10*(h+b)+21) ≤ e by
    unfold e; omega))
  have hv := d.unit_cost e
  have he : 2^e ≤ 2^e*d.vol := Nat.le_mul_of_pos_right _ d.vol_pos
  refine le_trans ?_ (d.small (show e+4 ≤ b*logStar (read W).card+104*((read W).card+b+1) by
    unfold e h; omega))
  rw [pow_add,mul_right_comm]
  unfold e h at *
  unfold Data.vol at *
  omega

theorem disjoint_spec : DataDisjoint 104 (disjoint (V := V)) := by
  intro d hd W hw hn b
  refine ⟨?_,?_,hd.disjoint_time hn b⟩
  · simp only [disjoint,Code.val_bind]; rw [hd.card W,program_val]
    exact (hd.fold_spec W (schedule (read W).card b) none (by simp)).1
  · simp only [disjoint,Code.val_bind]; rw [hd.card W,program_val]
    intro he X hb hx hf
    obtain ⟨s⟩ := sweep_exists hw hf hx hb
    obtain ⟨q,hq⟩ := Realize.run_correct hd s (prepare s.profile).val hn
    have bad := ((hd.fold_spec W (schedule (read W).card b) none (by simp)).2 he).2
      ⟨s.profile,q⟩ (schedule_mem _)
    apply bad
    change d.GoodSet W b (d.run (prepare s.profile).val W q).val.1
    rw [hq]
    simp only [GoodSet,read_bits]
    exact ⟨s.budget,s.disjoint,s.fvs⟩

end DFVS.Indexed.Data
