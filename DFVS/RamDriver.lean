import DFVS.RamPhysical

/-!
# Running the transition function until the first halt

The driver receives the hardware all-ones word. It uses this word as a
decreasing limit and stops at the first terminal state. In particular
it never needs to evaluate the program to determine how long to run it.
-/
namespace DFVS.Indexed.WordRAM
open Control Function Compression RamAddress
variable {w : ℕ} {α : Type}

def dispatch (high : Last w) : ℕ → State w α → State w α
  | 0, z => z
  | i+1, z =>
    match z.2 with
    | .run .. => dispatch high i (stepAt high z)
    | _ => z

theorem dispatch_first (high : Last w) (z : State w α) (x : α) {t r : ℕ} (h : t ≤ r)
    (halt : (step^[t] z).2 = .done x)
    (before : ∀ i < t, (step^[i] z).2 ≠ .overflow ∧ ∀ y, (step^[i] z).2 ≠ .done y) :
    dispatch high r z = step^[t] z := by
  induction t generalizing z r with
  | zero =>
    change z.2 = .done x at halt
    cases r with
    | zero => rfl
    | succ => rw [dispatch,halt]; rfl
  | succ t ih =>
    cases r with
    | zero => omega
    | succ r =>
      have start := before 0 (Nat.zero_lt_succ t)
      rw [iterate_zero_apply] at start
      rw [dispatch]
      cases he : z.2 with
      | overflow => exact (start.1 he).elim
      | done y => exact (start.2 y he).elim
      | run =>
        rw [stepAt_eq,iterate_succ_apply]
        apply ih _ (Nat.le_of_succ_le_succ h)
        · rwa [← iterate_succ_apply]
        · intro i hi
          rw [← iterate_succ_apply]
          exact before _ (Nat.succ_lt_succ hi)

theorem dispatch_exact (high : Last w) (p : Code α) (m : Control.Bank w)
    (h : p.time < 2^w) :
    dispatch high high.val.val (boot p m) = (⟨p.time,h⟩, .done p.val) := by
  have he := exact_run p m h
  rw [dispatch_first high _ _ (show p.time ≤ high.val.val by have := high.property; omega)
    he.1 (fun i hi => (he.2 i hi).2)]
  refine Prod.ext ?_ he.1
  rw [run p m h]

/-- Given the deadline proof, the two exceptional branches are impossible.
The proof argument and the evidence that the result is terminal are erased. -/
def result (z : State w α) (ok : ∃ x, z.2 = .done x) : α × ℕ :=
  match he : z.2 with
  | .done x => (x,z.1.val)
  | .run .. => False.elim (by obtain ⟨x,hx⟩ := ok; rw [he] at hx; contradiction)
  | .overflow => False.elim (by obtain ⟨x,hx⟩ := ok; rw [he] at hx; contradiction)

def runWith (high : Last w) (p : Code α) (m : Control.Bank w) (h : p.time < 2^w) : α × ℕ :=
  result (dispatch high high.val.val (boot p m)) ⟨p.val,by rw [dispatch_exact high p m h]⟩

theorem runWith_eq (high : Last w) (p : Code α) (m : Control.Bank w) (h : p.time < 2^w) :
    runWith high p m h = (p.val,p.time) := by
  unfold runWith
  generalize_proofs
  generalize he : dispatch high high.val.val (boot p m) = z at *
  have hz := dispatch_exact high p m h
  rw [he] at hz
  clear he
  subst z
  rfl

variable (n : ℕ) (es : List (Fin n × Fin n)) (k : ℕ)

def solve : Option (Mask (Fin n)) × ℕ :=
  let s : Size := ⟨n,es.length,k⟩
  let M : Scratch n := fun _ => bit n false
  let z := runWith (ones s.bits) (execute es k M) (emptyBank s.bits)
    ((execute_spec es k M).2.trans_lt s.clock_fit)
  (z.1.map fetch,z.2)

theorem solve_spec :
    let z := solve n es k
    Minimum (relation n es) k ⟨z.1.map read,z.2⟩ ∧ z.2 ≤ bound n es.length k := by
  simp only [solve,runWith_eq,Option.map_map]
  exact execute_spec es k (fun _ => bit n false)

private theorem output_time (M : Scratch n) {d : Data (Fin n)} (hd : d.Valid)
    (a : Option (Mask (Fin n))) :
    (output M d a).time = if a.isSome then 2*n+3 else 1 := by
  cases a <;> simp [output,tabulate_time,hd.verts.length]

/-- Direct addressing preserves the order even when there are ties.
The extra time consists of the call to the search and its output routine. -/
theorem execute_eq (M : Scratch n) :
    let p := execute es k M
    let q := dfvs n es k
    p.val.map fetch = q.val ∧
      p.time = q.time + (if q.val.isSome then 2*n+4 else 2) := by
  have hd : (input es M).val.1.Valid := (input_eq es M).symm ▸ Data.load_valid n es
  let a := (input es M).certify (fun x => x.1.Valid) hd
  let b := (Data.load n es).certify Data.Valid (Data.load_valid n es)
  have ha := Code.certify_spec (input es M) (fun x => x.1.Valid) hd
  have hb := Code.certify_spec (Data.load n es) Data.Valid (Data.load_valid n es)
  have he : a.val.val.1 = b.val.val :=
    (congrArg Prod.fst ha.1).trans ((input_eq es M).trans hb.1.symm)
  have et : a.time = b.time :=
    ha.2.trans ((input_time es M).trans ((Data.loadFrom_spec n es zero).2.2.2.symm.trans hb.2.symm))
  have same : @Data.solveValid _ a.val.property.dictionary _ a.val.val.1 a.val.property oracleFree k =
      @Data.solveValid _ b.val.property.dictionary _ b.val.val b.val.property oracleFree k := by
    have z : (⟨a.val.val.1,a.val.property⟩ : Subtype Data.Valid) = b.val := Subtype.ext he
    exact congrArg (fun d : Subtype (Data.Valid (V := Fin n)) =>
      @Data.solveValid _ d.property.dictionary _ d.val d.property oracleFree k) z
  simp only [execute,dfvs,Code.val_bind,Code.time_bind]
  dsimp only [a,b] at same et
  rw [same,et]
  refine ⟨(output_spec _ a.val.property _).1,?_⟩
  rw [output_time n _ a.val.property]
  have sum (x y : ℕ) (c : Bool) :
      x + (y + (if c then 2*n+3 else 1) + 1) + 1 =
        x + y + 1 + (if c then 2*n+4 else 2) := by
    cases c <;> simp <;> omega
  exact sum _ _ _

end DFVS.Indexed.WordRAM
