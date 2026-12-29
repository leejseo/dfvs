import SplitPivot
import Publish

/-!
# Fixed control of the positive-return rounds

Registers 2 and 3 hold the budget and number of remaining rounds.
Register 4 receives a presence bit at each of two indexed call ports.
At the second port register 5 also receives the budget of a selected
plan, or zero on a retry. The masks stay in the indexed interface.
-/
namespace DFVS.Flat.Rounds
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words width)
open Indexed (Mask Division Code)

def program : Program .standard 6 := [
  .branch (.eq 3 0) 6,
  -- 1. Root query response. A zero asks for a smaller budget.
  .branch (.eq 4 0) 6,
  -- 2. Region response. On a plan halt with its returned budget.
  .branch (.eq 4 0) 4, .halt 5,
  .op (.bin .sub 3 3 1), .jump 0,
  -- 6. Return the current masks with the smaller budget.
  .op (.bin .sub 5 2 1), .halt 5]

theorem fixed : program.length = 8 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

variable {V : Type} {w q k t h c n : ℕ} {M N : Mem} {key : V → ℕ}
    {d : Indexed.Data V} {v : V} {S B R Y : Mask V} {p : Division V}

def bank (M : Mem) (k t h c : ℕ) : Data 6 := ⟨![0,1,k,t,h,c],M⟩

def start (M : Mem) (k t : ℕ) : State 6 := ⟨0,bank M k t 0 0⟩

/-- A contiguous instruction segment with a word bound at its entry. -/
structure Segment (w : ℕ) (x y : State 6) (n : ℕ) : Prop where
  init : x.data.Bounded w
  run : Runs w program x y n

theorem Segment.bounded {x y z : State 6} {r : ℕ} (s : Segment w x y n)
    (go : Runs w program x z r) : z.data.Bounded w := go.bounded s.init

theorem fits (hm : Words w M) (ho : Fits w 1) (hk : Fits w k) (ht : Fits w t)
    (hh : h ≤ 1) (hc : c ≤ k) : (bank M k t h c).Bounded w := by
  refine ⟨?_,hm⟩
  intro i
  fin_cases i
  · exact fits_zero _
  · exact ho
  · exact hk
  · exact ht
  · exact ho.of_le hh
  · exact hk.of_le hc

theorem zero (hm : Words w M) (ho : Fits w 1) (hk : Fits w k) :
    Segment w (start M k 0) ⟨6,bank M k 0 0 0⟩ 1 := by
  refine ⟨fits hm ho hk (fits_zero _) (Nat.zero_le _) (Nat.zero_le _),.single ?_⟩
  unfold Next
  rw [step_branch (c := .eq 3 0) (t := 6) (by rfl),if_pos (by rfl)]
  rfl

theorem query (hm : Words w M) (ho : Fits w 1) (hk : Fits w k) (ht : Fits w (t+1)) :
    Segment w (start M k (t+1)) ⟨1,bank M k (t+1) 0 0⟩ 1 := by
  refine ⟨fits hm ho hk ht (Nat.zero_le _) (Nat.zero_le _),.single ?_⟩
  unfold Next
  rw [step_branch (c := .eq 3 0) (t := 6) (by rfl),
    if_neg (show ¬(Cond.eq 3 0).Holds (start M k (t+1)).data from Nat.succ_ne_zero _)]
  rfl

theorem fail (hm : Words w M) (ho : Fits w 1) (hk : Fits w k) (ht : Fits w t) :
    Segment w ⟨1,bank M k t 0 0⟩ ⟨6,bank M k t 0 0⟩ 1 := by
  refine ⟨fits hm ho hk ht (Nat.zero_le _) (Nat.zero_le _),.single ?_⟩
  unfold Next
  rw [step_branch (c := .eq 4 0) (t := 6) (by rfl),if_pos (by rfl)]

theorem pair (hm : Words w M) (ho : Fits w 1) (hk : Fits w k) (ht : Fits w t) :
    Segment w ⟨1,bank M k t 1 0⟩ ⟨2,bank M k t 1 0⟩ 1 := by
  refine ⟨fits hm ho hk ht le_rfl (Nat.zero_le _),.single ?_⟩
  unfold Next
  rw [step_branch (c := .eq 4 0) (t := 6) (by rfl),
    if_neg (show ¬(Cond.eq 4 0).Holds (bank M k t 1 0) from Nat.one_ne_zero)]

theorem plan (hm : Words w M) (ho : Fits w 1) (hk : Fits w k) (ht : Fits w t)
    (hp : c ≤ k) : Segment w ⟨2,bank M k t 1 c⟩ ⟨3,bank M k t 1 c⟩ 1 ∧
      step w program ⟨3,bank M k t 1 c⟩ = .halt c := by
  refine ⟨⟨fits hm ho hk ht le_rfl hp,.single ?_⟩,
    step_halt (s := ⟨3,bank M k t 1 c⟩) (i := 5) rfl⟩
  unfold Next
  rw [step_branch (c := .eq 4 0) (t := 4) (by rfl),
    if_neg (show ¬(Cond.eq 4 0).Holds (bank M k t 1 c) from Nat.one_ne_zero)]

theorem retry (hm : Words w M) (ho : Fits w 1) (hk : Fits w k) (ht : Fits w (t+1)) :
    Segment w ⟨2,bank M k (t+1) 0 0⟩ (start M k t) 3 := by
  have h₀ : Next w program ⟨2,bank M k (t+1) 0 0⟩ ⟨4,bank M k (t+1) 0 0⟩ := by
    unfold Next
    rw [step_branch (c := .eq 4 0) (t := 4) rfl,if_pos (by rfl)]
  have h₁ : Next w program ⟨4,bank M k (t+1) 0 0⟩ ⟨5,bank M k t 0 0⟩ := by
    refine step_op (s := ⟨4,bank M k (t+1) 0 0⟩) (o := .bin .sub 3 3 1) rfl ?_
    change (bank M k (t+1) 0 0).put w 3 (t+1-1) = _
    rw [Nat.add_sub_cancel,Data.put_of_fits (ht.of_le (Nat.le_succ _))]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext i; fin_cases i <;> rfl
  exact ⟨fits hm ho hk ht (Nat.zero_le _) (Nat.zero_le _),
    .head _ _ _ _ h₀ (.head _ _ _ _ h₁ (.single (step_jump (t := 0) rfl)))⟩

theorem smaller (hm : Words w M) (ho : Fits w 1) (hk : Fits w k) (ht : Fits w t) :
    Segment w ⟨6,bank M k t 0 0⟩ ⟨7,bank M k t 0 (k-1)⟩ 1 ∧
      step w program ⟨7,bank M k t 0 (k-1)⟩ = .halt (k-1) := by
  refine ⟨⟨fits hm ho hk ht (Nat.zero_le _) (Nat.zero_le _),.single ?_⟩,
    step_halt (s := ⟨7,bank M k t 0 (k-1)⟩) (i := 5) rfl⟩
  refine step_op (s := ⟨6,bank M k t 0 0⟩) (o := .bin .sub 5 2 1) rfl ?_
  change (bank M k t 0 0).put w 5 (k-1) = _
  rw [Data.put_of_fits (hk.of_le (Nat.sub_le _ _))]
  apply congrArg some
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl


variable [Fintype V] [DecidableEq V]

/-- The two calls at instructions 1 and 2 still use indexed data.
The last two indices count controller instructions, including the
halt, and the actual indexed work, respectively. -/
inductive Trace (w : ℕ) (M : Mem) (d : Indexed.Data V) (v : V) (k : ℕ) :
    ℕ → Mask V → Mask V → Division V → ℕ → ℕ → Prop where
  | exhausted {S B : Mask V}
      (beginLoop : Segment w (start M k 0) ⟨6,bank M k 0 0 0⟩ 1)
      (sub : Segment w ⟨6,bank M k 0 0 0⟩ ⟨7,bank M k 0 0 (k-1)⟩ 1)
      (halt : step w program ⟨7,bank M k 0 0 (k-1)⟩ = .halt (k-1)) :
      Trace w M d v k 0 S B (Indexed.Data.smaller k S B) 3 0
  | failure {t : ℕ} {S B : Mask V}
      (beginLoop : Segment w (start M k (t+1)) ⟨1,bank M k (t+1) 0 0⟩ 1)
      (root : (d.rootPair v B k).val = none)
      (branch : Segment w ⟨1,bank M k (t+1) 0 0⟩ ⟨6,bank M k (t+1) 0 0⟩ 1)
      (sub : Segment w ⟨6,bank M k (t+1) 0 0⟩ ⟨7,bank M k (t+1) 0 (k-1)⟩ 1)
      (halt : step w program ⟨7,bank M k (t+1) 0 (k-1)⟩ = .halt (k-1)) :
      Trace w M d v k (t+1) S B (Indexed.Data.smaller k S B) 4 (d.rootPair v B k).time
  | selected {t : ℕ} {S B R Y : Mask V} {p : Division V}
      (beginLoop : Segment w (start M k (t+1)) ⟨1,bank M k (t+1) 0 0⟩ 1)
      (root : (d.rootPair v B k).val = some (R,Y))
      (branch : Segment w ⟨1,bank M k (t+1) 1 0⟩ ⟨2,bank M k (t+1) 1 0⟩ 1)
      (region : (d.regions k S B R Y).val.1 = some p)
      (accept : Segment w ⟨2,bank M k (t+1) 1 p.budget⟩ ⟨3,bank M k (t+1) 1 p.budget⟩ 1)
      (halt : step w program ⟨3,bank M k (t+1) 1 p.budget⟩ = .halt p.budget) :
      Trace w M d v k (t+1) S B p 4
        ((d.rootPair v B k).time+(d.regions k S B R Y).time)
  | again {t n c : ℕ} {S B R Y : Mask V} {p : Division V}
      (beginLoop : Segment w (start M k (t+1)) ⟨1,bank M k (t+1) 0 0⟩ 1)
      (root : (d.rootPair v B k).val = some (R,Y))
      (branch : Segment w ⟨1,bank M k (t+1) 1 0⟩ ⟨2,bank M k (t+1) 1 0⟩ 1)
      (region : (d.regions k S B R Y).val.1 = none)
      (repeatLoop : Segment w ⟨2,bank M k (t+1) 0 0⟩ (start M k t) 3)
      (tail : Trace w M d v k t (d.regions k S B R Y).val.2.1
        (d.regions k S B R Y).val.2.2 p n c) :
      Trace w M d v k (t+1) S B p (5+n)
        ((d.rootPair v B k).time+(d.regions k S B R Y).time+c)

/-- Both possible plans of a successful region call have a word-sized
budget as soon as the input budget fits. No stage invariant is needed. -/
theorem region_budget (r : (d.regions k S B R Y).val.1 = some p) :
    p.budget ≤ k := by
  have finish (U L T : Mask V) : (d.finishRegion k U L T).val.budget ≤ k := by
    simp only [Indexed.Data.finishRegion,Code.val_bind,Code.val_pure]
    split <;> simp
  simp only [Indexed.Data.regions,Code.val_bind,Code.val_pure] at r
  split at r
  · split at r
    · contradiction
    · cases r; exact finish _ _ _
  · cases r; exact finish _ _ _

theorem execute (d : Indexed.Data V) (v : V) (hm : Words w M)
    (ho : Fits w 1) (hk : Fits w k) (ht : Fits w t) (S B : Mask V) :
    ∃ p n c, Trace w M d v k t S B p n c := by
  induction t generalizing S B with
  | zero =>
    obtain ⟨sub,halt⟩ := smaller hm ho hk (fits_zero _)
    exact ⟨_,_,_,.exhausted (zero hm ho hk) sub halt⟩
  | succ t ih =>
    have first := query hm ho hk ht
    cases hr : (d.rootPair v B k).val with
    | none =>
      obtain ⟨sub,halt⟩ := smaller hm ho hk ht
      exact ⟨_,_,_,.failure first hr (fail hm ho hk ht) sub halt⟩
    | some pairXY =>
      rcases pairXY with ⟨R,Y⟩
      have second := pair hm ho hk ht
      cases he : (d.regions k S B R Y).val.1 with
      | some p =>
        obtain ⟨selectPlan,halt⟩ := plan hm ho hk ht (region_budget he)
        exact ⟨_,_,_,.selected first hr second he selectPlan halt⟩
      | none =>
        obtain ⟨p,n,c,go⟩ := ih (ht.of_le (Nat.le_succ _))
          (d.regions k S B R Y).val.2.1 (d.regions k S B R Y).val.2.2
        exact ⟨_,_,_,.again first hr second he (retry hm ho hk ht) go⟩


theorem Trace.correct (r : Trace w M d v k t S B p n c) :
    p = (d.rounds v k t S B).val ∧ n+c ≤ 8*(d.rounds v k t S B).time ∧ p.budget ≤ k := by
  induction r with
  | exhausted =>
    rw [Indexed.Data.rounds,Code.time_pure]
    exact ⟨rfl,by decide,Nat.sub_le _ _⟩
  | failure _ root =>
    rw [Indexed.Data.rounds,Code.val_bind,Code.time_bind]
    simp only [root,Code.time_pure]
    exact ⟨rfl,by omega,Nat.sub_le _ _⟩
  | selected _ root _ region =>
    rw [Indexed.Data.rounds,Code.val_bind,Code.time_bind]
    simp only [root,Code.val_bind,Code.time_bind,region,Code.time_pure]
    exact ⟨rfl,by omega,region_budget region⟩
  | again _ root _ region _ _ ih =>
    rw [Indexed.Data.rounds,Code.val_bind,Code.time_bind]
    simp only [root,Code.val_bind,Code.time_bind,region,Code.val_step,Code.time_step]
    exact ⟨ih.1,by have := ih.2.1; omega,ih.2.2⟩

theorem Trace.exit (r : Trace w M d v k t S B p n c) :
    ∃ pc i h, (pc = 3 ∨ pc = 7) ∧
      (bank M k i h p.budget).Bounded w ∧
      step w program ⟨pc,bank M k i h p.budget⟩ = .halt p.budget := by
  induction r with
  | exhausted _ sub halt => exact ⟨7,_,_,.inr rfl,sub.run.bounded sub.init,halt⟩
  | failure _ _ _ sub halt => exact ⟨7,_,_,.inr rfl,sub.run.bounded sub.init,halt⟩
  | selected _ _ _ _ accept halt => exact ⟨3,_,_,.inl rfl,accept.run.bounded accept.init,halt⟩
  | again _ _ _ _ _ _ ih => exact ih

/-- The rounds allowance is zero unless a pivot and a positive
budget are both present. Include three subsequent mask publications. -/
def charge (d : Indexed.Data V) (k : ℕ) :=
  SplitStart.ram d.vs.length k (d.pivot Indexed.zero).val + Pivot.charge d +
    PivotReply.cost (d.pivot Indexed.zero).val + 8*SplitPivot.rounds d k + 3 * Publish.cost d

theorem charge_le (hd : d.Valid) (k : ℕ) :
    charge d k ≤ 24*(d.split k).time := by
  rw [charge,SplitStart.indexed_time hd k,
    show SplitStart.residual d k = (d.pivot Indexed.zero).time + SplitPivot.rounds d k from rfl]
  have h := Pivot.charge_sharp d
  have hu := PivotReply.cost_le (d.pivot Indexed.zero).val
  unfold Publish.cost
  cases e : (d.pivot Indexed.zero).val with
  | none =>
    rw [e] at hu
    simp only [SplitStart.ram]
    split <;> omega
  | some v =>
    rw [e] at hu
    simp only [SplitStart.ram]
    split <;> split <;> omega


/-- On a positive return the counter is precisely the halt word of
the split prefix. Otherwise no controller execution is required. -/
structure Started (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (k : ℕ)
    : Prop extends SplitPivot.Started q M N key d k where
  continuation : ∀ v, (d.pivot Indexed.zero).val = some v → k ≠ 0 →
    ∃ p n c,
      Trace (width q) N d v k (SplitStart.status k (some v)) (Indexed.single v)
        (Indexed.diff Indexed.one (Indexed.single v)) p n c ∧
      SplitStart.answer d k = some p ∧ n+c ≤ 8*SplitPivot.rounds d k

omit [Fintype V] [DecidableEq V] in
theorem counter_fits (hv : d.vol ≤ q) (hk : k ≤ q) : Fits (width q) (k+1) := by
  unfold Indexed.Data.vol at hv
  have hw := Slots.room (q := q) (i := 0) (by omega) (by omega)
  unfold Slots.stride at hw
  exact hw.of_le (by omega)

theorem lift (e : SplitPivot.Started q M N key d k) (hv : d.vol ≤ q) (hk : k ≤ q) :
    Started q M N key d k := by
  refine ⟨e,?_⟩
  intro v hp hpos
  have ht := counter_fits hv hk
  obtain ⟨p,n,c,r⟩ := execute d v e.words (ht.of_le (by omega)) (ht.of_le (Nat.le_succ _))
    ht (Indexed.single v) (Indexed.diff Indexed.one (Indexed.single v))
  simp only [SplitStart.answer,SplitPivot.rounds,SplitStart.status,hp,hpos,↓reduceIte]
  exact ⟨p,n,c,r,congrArg some r.correct.1.symm,r.correct.2.1⟩

theorem Started.result (e : Started q M N key d k) (hd : d.Valid)
    (hp : (d.pivot Indexed.zero).val = some v) (hpos : k ≠ 0) :
    ∃ p n c, Trace (width q) N d v k (k+1) (Indexed.single v)
        (Indexed.diff Indexed.one (Indexed.single v)) p n c ∧
      (d.split k).val = some p ∧ n+c ≤ 8*SplitPivot.rounds d k := by
  obtain ⟨p,n,c,r,eq,h⟩ := e.continuation v hp hpos
  rw [SplitStart.status,if_neg hpos] at r
  exact ⟨p,n,c,r,(SplitStart.agreement hd k).symm.trans eq,h⟩

end DFVS.Flat.Rounds
