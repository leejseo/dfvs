import DFVS.RamMachine
import DFVS.RamLabel
import DFVS.RamLift
import DFVS.RamInput
import DFVS.RamLayout
import DFVS.RamFilter

/-!
# Putting bounded-word checks into the recursion

The first result is a comparison of mixed charges. Proposal generation,
cuts, subgraph construction and recursive splitting keep their scan charges.
The second result gives a complete bounded-word decision at the base cases.
-/
namespace DFVS.Ram
open Finset Compression RamCycle

noncomputable section
variable {V : Type} [Fintype V]

/-- Label the current vertex type and feed the original proposals to the
bounded-word checker. The choice of layout is a specification device. -/
def call [DecidableEq V] (G : V → V → Prop) (W : Finset V) (b : ℕ) : Run V :=
  let e := Fintype.equivFin V
  let g := Classical.choose (rows_exist (RamLabel.graph e G))
  RamLabel.indexed e G g W b

theorem call_good : RamLift.Good (@call) 18 := by
  intro V _ _ G W b hw
  let e := Fintype.equivFin V
  obtain ⟨hg,hs⟩ := Classical.choose_spec (rows_exist (RamLabel.graph e G))
  exact RamLabel.indexed_spec e G _ hg hs W hw b

def hybrid (G : V → V → Prop) (k : ℕ) := RamLift.solve (@call) G k

theorem hybrid_eq (G : V → V → Prop) (k : ℕ) :
    (hybrid G k).out = (dfvs G k).out ∧ (hybrid G k).work ≤ 18 * (dfvs G k).work :=
  RamLift.solve_spec (by decide) call_good G k

theorem hybrid_spec (G : V → V → Prop) (k : ℕ) :
    Minimum G k (hybrid G k) ∧
    (hybrid G k).work ≤ 2^(k*logStar k + 88*(k+1)) * (Fintype.card V + arcCount G) := by
  obtain ⟨he,hc⟩ := hybrid_eq G k
  obtain ⟨hm,ht⟩ := theorem2 G k
  constructor
  · unfold Minimum Correct
    rw [he]
    exact hm
  · refine hc.trans ((Nat.mul_le_mul_left 18 ht).trans ?_)
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    refine le_trans (Nat.mul_le_mul_right _ (by decide : 18 ≤ 2^5)) ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every nonempty call accounts for its initial cycle scan. -/
theorem scan_le (G : V → V → Prop) (k : ℕ) :
    3*(Fintype.card V + arcCount G) ≤ (dfvs G k).work := by
  let q : Recursive.Graph.{0} := ⟨V,inferInstance,G⟩
  change 3*q.size ≤ (Recursive.measuredSearch (q.size + k + 1) q k).work
  have h : 3*q.size ≤ (Recursive.meteredSplit q k).2 := by
    unfold Recursive.meteredSplit
    split
    · split
      · exact le_rfl
      · exact Nat.le_add_right _ _
    · exact le_rfl
  rw [Recursive.measuredSearch]
  split
  · rename_i he
    rw [he, mul_zero]
  · dsimp only
    cases (Recursive.meteredSplit q k).1 with
    | none => exact h
    | some p => exact h.trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

end

variable {n m : ℕ}

inductive Decision (n : ℕ) where
  | emptySet
  | infeasible
  | cycle (v : Fin n)
  deriving DecidableEq, Repr

/-- The initial graph has no deleted vertices. The empty answer needs
only a tag. A cycle with positive budget requests further search. -/
def entry (g : Input n) (m k : ℕ) : Decision n × ℕ :=
  let r := runFor (g.withMask (fun _ => false)) (3*n+m+1)
  let ans := match r.1 with
    | none => Decision.emptySet
    | some v => if k = 0 then .infeasible else .cycle v
  (ans,1+n+r.2+1)

theorem entry_spec (g : Input n) (hm : m = g.arcs) (k : ℕ) :
    let r := entry g m k
    r.2 ≤ 4*n+m+3 ∧
    match r.1 with
    | .emptySet => (dfvs g.graph k).out = some ∅
    | .infeasible => (dfvs g.graph k).out = none
    | .cycle v => 0 < k ∧ Pos g.graph ∅ v v := by
  obtain ⟨ha,hp,hc⟩ := runFor_spec (g.withMask (fun _ => false)) (m := m) hm
  have he : (g.withMask (fun _ => false)).removed = ∅ := by
    simp [RamCheck.members]
  rw [he,Input.withMask_graph] at ha hp
  dsimp only [entry]
  refine ⟨by omega,?_⟩
  cases hr : (runFor (g.withMask (fun _ => false)) (3*n+m+1)).1 with
  | none =>
    have hf := ha.mp hr
    obtain ⟨hc,ho⟩ := (theorem2 g.graph k).1
    change (dfvs g.graph k).out = some ∅
    cases hd : (dfvs g.graph k).out with
    | none => exact (hc.2 hd ∅ (by simp) hf).elim
    | some X => rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero (ho X hd ∅ hf))]
  | some v =>
    have h := hp v hr
    by_cases hk : k = 0
    · simp only [if_pos hk]
      rw [no_answer_iff]
      rintro ⟨X,hx,hy⟩
      rw [card_eq_zero.mp (by omega : X.card = 0)] at hy
      exact hy v h
    · simp only [if_neg hk]
      exact ⟨Nat.pos_of_ne_zero hk,h⟩

/-- This comparison with the original counter holds on every simple
indexed input, including the empty instance, where the scan charge is zero. -/
theorem entry_cost (g : Input n) (hm : m = g.arcs) (hs : g.Simple) (k : ℕ) :
    (entry g m k).2 ≤ 2 * (dfvs g.graph k).work + 3 := by
  have h := scan_le g.graph k
  rw [Fintype.card_fin,← g.arcs_eq hs,← hm] at h
  have := (entry_spec g hm k).1
  omega

def Decision.decode : Decision n → Option (Option (Finset (Fin n)))
  | .emptySet => some (some ∅)
  | .infeasible => some none
  | .cycle _ => none

/-- No abstract search is needed when the budget is zero or the graph
is already acyclic. The outer option distinguishes a pending search. -/
theorem base (g : Input n) (hm : m = g.arcs) (k : ℕ) (h : k = 0 ∨ FVS g.graph ∅) :
    (entry g m k).1.decode = some (dfvs g.graph k).out ∧
    (entry g m k).2 ≤ 4*n + m + 3 := by
  obtain ⟨ht,ha⟩ := entry_spec g hm k
  refine ⟨?_,ht⟩
  cases he : (entry g m k).1 <;> rw [he] at ha
  · exact congrArg some (Eq.symm ha)
  · exact congrArg some (Eq.symm ha)
  · rename_i v
    exact (h.elim (Nat.ne_of_gt ha.1) (fun hf => hf v ha.2)).elim

/-- The clocks of the two checks and all record charges fit in one word
at the width used here. No loop counts through the exponential time bound. -/
theorem clocks_fit (n m b : ℕ) :
    let w := width n m b
    3*n+1 < 2^w ∧ 3*n+m+1 < 2^w ∧ 10*n+m+6 < 2^w ∧ b < 2^w := by
  dsimp only
  exact ⟨fits (by omega),fits (by omega),fits (by omega),fits (by omega)⟩

/-- A zero countdown in the clearing phase selects the search instruction.
This also handles a graph with no vertices. -/
inductive Phase (n : ℕ) where
  | cold (w : State n)
  | active (x : Init n)
  | reply (a : Option (Fin n))
  | done (d : Decision n)

def entryStep (g : Input n) (k : ℕ) : Phase n → Phase n
  | .cold w => .active (boot w)
  | .active x =>
    if x.1.val = 0 then
      match RamCycle.step (g.withMask (fun _ => false)) x.2 with
      | .inl a => .reply a
      | .inr w => .active (0,w)
    else .active (clearTick x)
  | .reply none => .done .emptySet
  | .reply (some v) => .done (if k = 0 then .infeasible else .cycle v)
  | .done d => .done d

open Function

private theorem entryClear (g : Input n) (k : ℕ) (x : Init n) (j : ℕ) (hj : x.1.val = j) :
    (entryStep g k)^[j] (.active x) = .active (clearTick^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have hn : x.1.val ≠ 0 := by omega
    rw [iterate_succ_apply,entryStep,if_neg hn,iterate_succ_apply]
    apply ih
    simp only [clearTick,dif_neg hn,Fin.val_castSucc]
    omega

private theorem entryDFS (g : Input n) (k : ℕ)
    {w : State n} {j : ℕ} {a : Option (Fin n)}
    (h : Runs (g.withMask (fun _ => false)) w a j) :
    (entryStep g k)^[j] (.active (0,w)) = .reply a := by
  induction h with
  | halt _ ht =>
    rw [iterate_one,entryStep]
    simp only [Fin.val_zero,↓reduceIte,ht]
  | more _ ht _ ih =>
    rw [iterate_succ_apply,entryStep]
    simp only [Fin.val_zero,↓reduceIte,ht]
    exact ih

/-- The complete initial test, including register reset, scratch clearing
and the decision instruction. Its observed time is the first halt. -/
theorem entry_trace (g : Input n) (hm : m = g.arcs) (k : ℕ) (w : State n) :
    let r := entry g m k
    (entryStep g k)^[r.2] (.cold w) = .done r.1 ∧
    ∀ i < r.2, ∀ d, (entryStep g k)^[i] (.cold w) ≠ .done d := by
  let q := runFor (g.withMask (fun _ => false)) (3*n+m+1)
  have h : Runs (g.withMask (fun _ => false)) (blank n) q.1 q.2 := by
    subst m
    exact (run_trace _).2
  have hp : (entryStep g k)^[1+n+q.2] (.cold w) = .reply q.1 := by
    rw [add_comm (1+n),iterate_add_apply,add_comm 1 n,iterate_succ_apply,entryStep,
      entryClear g k (boot w) n rfl,clear_spec]
    exact entryDFS g k h
  constructor
  · change (entryStep g k)^[1+n+q.2+1] (.cold w) = .done _
    rw [iterate_succ_apply',hp]
    dsimp only [entry]
    change entryStep g k (.reply q.1) = .done (match q.1 with
      | none => Decision.emptySet
      | some v => if k = 0 then .infeasible else .cycle v)
    cases q.1 <;> rfl
  · intro i hi d he
    change i < 1+n+q.2+1 at hi
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show i ≤ 1+n+q.2 by omega)
    rw [hj,add_comm i,iterate_add_apply,he,iterate_fixed
      (show entryStep g k (.done d) = .done d from rfl)] at hp
    contradiction

end DFVS.Ram
