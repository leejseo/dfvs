import DFVS.Main

/-!
# A scan of the three vertex masks at the end of a branch

An input bit is addressed by the vertex number. The program keeps a loop
index, a count and a flag. Its transition reads three bits, increments the
count if necessary and updates the flag. The interpreter expands each round
into three transitions with a single memory read per transition.
-/
namespace DFVS.RamCheck
open Finset

abbrev Bits (n : ℕ) := Fin n → Bool
variable {n : ℕ}

/-- Interpretation of a memory bank. This is only used in specifications. -/
def members (X : Bits n) := univ.filter fun i => X i

@[simp] theorem mem_members {X : Bits n} {i : Fin n} :
    i ∈ members X ↔ X i = true := by simp [members]

/-- Supply the characteristic values of a mathematical set to the interface. -/
def bits (X : Finset (Fin n)) : Bits n := fun i => decide (i ∈ X)

@[simp] theorem members_bits (X : Finset (Fin n)) : members (bits X) = X := by
  ext i
  simp [bits]

structure Reg where
  count : ℕ
  ok : Bool
  deriving DecidableEq, Repr

def start : Reg := ⟨0, true⟩

/-- X records deletions, U the unprocessed terminals and W the protected set. -/
def step (X U W : Bits n) (i : Fin n) (s : Reg) : Reg :=
  let x := X i
  ⟨s.count + (if x then 1 else 0), s.ok && !U i && !(x && W i)⟩

/-- Execute the first j transitions, in increasing address order. -/
def scan (X U W : Bits n) : (j : ℕ) → j ≤ n → Reg × ℕ
  | 0, _ => (start, 0)
  | j+1, hj =>
    let t := scan X U W j (by omega)
    (step X U W ⟨j,hj⟩ t.1,t.2+1)

private def hits (X : Bits n) (j : ℕ) :=
  (members X).filter fun i => i.val < j

private theorem next_hits (X : Bits n) (j : ℕ) (hj : j < n) :
    (hits X (j+1)).card = (hits X j).card + if X ⟨j,hj⟩ then 1 else 0 := by
  by_cases hx : X ⟨j,hj⟩ = true
  · have h : hits X (j+1) = insert ⟨j,hj⟩ (hits X j) := by
      ext i
      by_cases hi : i.val = j
      · have hi' : i = ⟨j,hj⟩ := Fin.ext hi
        simp [hi',hits,hx]
      · have he : i ≠ ⟨j,hj⟩ := fun e => hi (congrArg Fin.val e)
        simp [hits,he]; omega
    rw [h,card_insert_of_notMem (by simp [hits]), if_pos hx]
  · have h : hits X (j+1) = hits X j := by
      ext i
      by_cases hi : i.val = j
      · have hi' : i = ⟨j,hj⟩ := Fin.ext hi
        simp [hi',hits,hx]
      · simp [hits]; omega
    rw [h,if_neg hx,add_zero]

/-- In particular, no intermediate register needs to hold a number above n. -/
theorem scan_spec (X U W : Bits n) (j : ℕ) (hj : j ≤ n) :
    let t := scan X U W j hj
    t.2 = j ∧ t.1.count ≤ j ∧
    t.1.count = ((members X).filter fun i => i.val < j).card ∧
    (t.1.ok = true ↔ ∀ i : Fin n, i.val < j → U i = false ∧
      ¬ (X i = true ∧ W i = true)) := by
  induction j with
  | zero => simp [scan,start]
  | succ j ih =>
    obtain ⟨ht,hc,he,hok⟩ := ih (by omega)
    simp only [scan,step,ht,he,Bool.and_eq_true,Bool.not_eq_true',hok]
    refine ⟨trivial, ?_, (next_hits X j hj).symm, ?_⟩
    · rw [he] at hc
      split <;> omega
    · simp only [Bool.and_eq_false_iff]
      constructor
      · rintro ⟨⟨hprev,hu⟩,hd⟩ i hi
        by_cases h : i.val = j
        · have eq : i = ⟨j,hj⟩ := Fin.ext h
          subst i
          cases hx : X ⟨j,hj⟩ <;> simp_all
        exact hprev i (by omega)
      · intro h
        have hz := h ⟨j,hj⟩ (by simp)
        refine ⟨⟨fun i hi => h i (by omega),hz.1⟩,?_⟩
        cases hx : X ⟨j,hj⟩ <;> simp_all

def test (X U W : Bits n) (b : ℕ) : Bool × ℕ :=
  let t := scan X U W n le_rfl
  (t.1.ok && decide (t.1.count ≤ b), t.2 + 1)

theorem test_spec (X U W : Bits n) (b : ℕ) :
    (test X U W b).2 = n+1 ∧
    ((test X U W b).1 = true ↔ members U = ∅ ∧
      (members X).card ≤ b ∧ Disjoint (members X) (members W)) := by
  obtain ⟨ht,_,hc,ho⟩ := scan_spec X U W n le_rfl
  have hf : ((members X).filter fun i => i.val < n) = members X :=
    filter_true_of_mem (fun i _ => i.isLt)
  rw [hf] at hc
  simp only [test,ht,Bool.and_eq_true,ho,hc,decide_eq_true_eq,disjoint_left,
    eq_empty_iff_forall_notMem,mem_members]
  constructor
  · trivial
  constructor
  · rintro ⟨h,hb⟩
    exact ⟨fun i => by simp [(h i i.isLt).1],hb,fun i hx hw => (h i i.isLt).2 ⟨hx,hw⟩⟩
  · rintro ⟨hu,hb,hd⟩
    exact ⟨fun i _ => ⟨Bool.not_eq_true _ |>.mp (hu i),fun h => hd h.1 h.2⟩,hb⟩

/-- A finite control for the mask scan. The natural-number count in a
reachable configuration is at most the current index, by scan_spec. -/
inductive PC (n : ℕ) where
  | readX (j : Fin (n+1)) (s : Reg)
  | readU (i : Fin n) (s : Reg) (x : Bool)
  | readW (i : Fin n) (s : Reg) (x u : Bool)
  | halt (yes : Bool)
  deriving DecidableEq, Repr

def tick (X U W : Bits n) (b : ℕ) : PC n → PC n
  | .readX j s =>
    if h : j.val < n then
      let i : Fin n := ⟨j,h⟩
      .readU i s (X i)
    else .halt (s.ok && decide (s.count ≤ b))
  | .readU i s x => .readW i s x (U i)
  | .readW i s x u =>
    .readX i.succ ⟨s.count + (if x then 1 else 0),s.ok && !u && !(x && W i)⟩
  | .halt r => .halt r

def drive (X U W : Bits n) (b : ℕ) : ℕ → PC n
  | 0 => .readX 0 start
  | t+1 => tick X U W b (drive X U W b t)

theorem drive_scan (X U W : Bits n) (b j : ℕ) (hj : j ≤ n) :
    drive X U W b (3*j) = .readX ⟨j,by omega⟩ (scan X U W j hj).1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,drive,drive,drive,ih (by omega)]
    simp only [tick, dif_pos (show j < n from hj),scan,step]
    rfl

theorem drive_test (X U W : Bits n) (b : ℕ) :
    drive X U W b (3*n+1) = .halt (test X U W b).1 := by
  rw [drive,drive_scan X U W b n le_rfl]
  simp [tick,test]

/-- The loop deadline depends only on the header. The result bit is read
from the halt tag. -/
def run (X U W : Bits n) (b : ℕ) :=
  match drive X U W b (3*n+1) with
  | .halt ok => ok
  | _ => false

theorem run_spec (X U W : Bits n) (b : ℕ) :
    run X U W b = true ↔ members U = ∅ ∧
      (members X).card ≤ b ∧ Disjoint (members X) (members W) := by
  unfold run
  rw [drive_test]
  exact (test_spec X U W b).2

end DFVS.RamCheck
