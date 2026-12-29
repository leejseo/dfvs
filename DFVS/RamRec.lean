import DFVS.RamRecDriver
import DFVS.RamRecStorage

/-!
# Recursive search starting at the graph lists

The two initial counting calls have the same cost as in solveValid.
The driver returns the number of controller transitions, while the
sum of the charges recovers the original indexed cost, including the
primitive subroutines. The last transition to the halt state carries
zero indexed charge.
-/
namespace DFVS.Indexed.RecControl
open Function Compression
variable {V : Type}

/-- Count successful splits in the search tree. -/
def Tree.forks : Tree → ℕ
  | .leaf => 0
  | .fork a b => a.forks + b.forks + 1

theorem Tree.length (u : Tree) : u.events.length = 4*u.forks+1 := by
  induction u with
  | leaf => rfl
  | fork a b ha hb =>
    simp only [events,forks,List.length_cons,List.length_append,List.length_nil,ha,hb]
    omega

theorem steps_forks (t : Task V) : steps t = 4*(tree t).forks + 2 := by
  rw [steps_eq,Tree.length]

private theorem running_charge {m : Machine V} (h : ∀ x, tick m ≠ .done x) :
    1 ≤ control m := by
  cases m with
  | done x => exact (h x rfl).elim
  | ret x s =>
    cases s with
    | base => exact (h x rfl).elim
    | left | right => exact le_rfl
  | enter t s =>
    simp only [control,Task.overhead]
    split
    · exact le_rfl
    split
    · exact le_rfl
    split <;> decide

private theorem running_bound (m : Machine V) (i : ℕ)
    (h : ∀ j < i, ∀ x, tick^[j] m ≠ .done x) :
    i ≤ bill control i m + 1 := by
  induction i generalizing m with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    by_cases hi : i = 0
    · subst i; omega
    have h1 := running_charge (m := m) (h 1 (by omega))
    have h2 := ih (tick m) (fun j hj => by
      rw [← iterate_succ_apply]
      exact h _ (Nat.succ_lt_succ hj))
    rw [bill]
    omega

theorem combined_time (t : Task V) :
    steps t + bill primitive (steps t) (start t) ≤ t.search.time+1 := by
  have := running_bound _ _ (first t).2
  rw [← exact_count]
  omega

section Valid
variable [DecidableEq V] (d : Data V) (hd : d.Valid) (k : ℕ)

/-- Use the list dictionary and the two lengths computed by the original
counting loops. -/
def root : Task V :=
  ⟨hd.dictionary,inferInstance,d,hd,k,(Code.size d.vs).val+(Code.size d.es).val+k+1⟩

def prelude (d : Data V) := (Code.size d.vs).time+(Code.size d.es).time+2

def solve : Answer V × ℕ := drive (start (root d hd k)) 0

def work : ℕ :=
  let t := root d hd k
  prelude d + (bill control (steps t) (start t) + bill primitive (steps t) (start t))

theorem root_fuel : (root d hd k).fuel = d.vs.length+d.es.length+k+1 := by
  simp only [root,Code.val_size]

omit [DecidableEq V] in
theorem prelude_eq (d : Data V) : prelude d = 2*d.vs.length+2*d.es.length+4 := by
  rw [prelude,Code.time_size,Code.time_size]
  omega

theorem solve_eq :
    let p := @Data.solveValid V hd.dictionary _ d hd oracleFree k
    (solve d hd k).1 = p.val ∧ work d hd k = p.time ∧
    (solve d hd k).2 = steps (root d hd k) := by
  rw [solve,drive_eq]
  refine ⟨rfl,?_,rfl⟩
  simp only [work,exact_count,prelude,root,Task.search,Data.solveValid,Code.time_bind]
  omega

theorem root_space (i : ℕ) :
    let m := tick^[i] (start (root d hd k))
    m.height ≤ d.vs.length+d.es.length+k+1 ∧
    m.cells d.vs.length ≤ (d.vs.length+d.es.length+k+1)*(5*d.vol)+d.vol := by
  rw [← root_fuel d hd k]
  exact ⟨height_bound _ _,resident (root d hd k) i⟩

variable [Fintype V]

theorem solve_spec :
    let t := root d hd k
    Minimum d.rel k ⟨(solve d hd k).1.map read,work d hd k⟩ ∧
    work d hd k ≤ 2^(k*logStar k+263*(k+1))*d.vol ∧
    prelude d + (solve d hd k).2 + bill primitive (solve d hd k).2 (start t) ≤
      work d hd k + 1 := by
  obtain ⟨ha,hb,hc⟩ := solve_eq d hd k
  have ht : hd.dictionary = (inferInstance : Fintype V) := Subsingleton.elim _ _
  rw [ht] at ha hb
  have hw := hd.solveValid_spec oracleFree_spec k
  refine ⟨?_,?_,?_⟩
  · rw [ha,hb]
    exact hw.1
  · rw [hb]
    exact hw.2
  simp only [hc,work,exact_count]
  have := combined_time (root d hd k)
  omega

end Valid
end DFVS.Indexed.RecControl
