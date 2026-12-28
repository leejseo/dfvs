import DFVS.Main

/-!
# A bounded-word machine for removing parallel arcs

Input consists of two indexed endpoint arrays in nondecreasing order of
source. No order is required among the targets in a row. Entries use
one-based vertex codes, leaving zero free as a timestamp. The machine
clears the target marks and scans the arrays from left to right. It
copies a pair to the next output slot only on its first occurrence.

A transition of the fixed control accesses at most one indexed cell.
It can also test registers, change control and update a bounded number
of registers by copying, incrementing or decrementing a word. All data
registers, cell values and addresses are bounded by max n m. Memory
banks are modelled as functions with single-cell writes. Iteration
counts and the predicates decoding output belong to the specification.
Uninitialized memory is arbitrary, including unused output slots.

The resulting compact array represents the graph passed to the DFVS
algorithm. The combined bound adds front-end transitions to the scan
charge of that algorithm. It does not charge for sorting arbitrary
labels into rows or assert a RAM bound for the solver.
-/

namespace DFVS.RamInput

variable {n m : ℕ}

structure Input (n m : ℕ) where
  src : Fin m → Fin n
  dst : Fin m → Fin n

def Input.Ordered (I : Input n m) := Monotone I.src

/-- At most m slots are used. The extra address m is a cursor sentinel. -/
structure Output (n m : ℕ) where
  len : Fin (m+1)
  src : Fin (m+1) → Fin (n+1)
  dst : Fin (m+1) → Fin (n+1)

inductive PC where
  | start | target | readMark | writeMark | writeSrc | writeDst | bump | advance
  deriving DecidableEq, Repr

structure State (n m : ℕ) where
  pc : PC
  clear : Fin (n+1)
  pos : Fin (m+1)
  x : Fin (n+1)
  y : Fin (n+1)
  old : Fin (n+1)
  mark : Fin (n+1) → Fin (n+1)
  out : Output n m

/-- Boot changes only the control and the three cursor registers. -/
def boot (s : State n m) : State n m :=
  {s with pc := .start, clear := Fin.last n, pos := 0, out := {s.out with len := 0}}

private def dec (x : Fin (n+1)) : Fin (n+1) := ⟨x.val - 1, by omega⟩

private def inc (x : Fin (n+1)) : Fin (n+1) := ⟨min (x.val + 1) n, by omega⟩

private theorem inc_val (x : Fin (n+1)) (hx : x.val < n) : (inc x).val = x.val+1 :=
  min_eq_left hx

/-- One transition. The three conditional output instructions take a
cycle each even if the mark suppresses their writes. Terminal states
are fixed points. -/
def step (I : Input n m) (s : State n m) : State n m :=
  match s.pc with
  | .start =>
    if s.clear = 0 then
      if h : s.pos.val < m then
        {s with pc := .target, x := (I.src ⟨s.pos.val,h⟩).succ}
      else s
    else {s with mark := Function.update s.mark s.clear 0, clear := dec s.clear}
  | .target =>
    if h : s.pos.val < m then
      {s with pc := .readMark, y := (I.dst ⟨s.pos.val,h⟩).succ}
    else s
  | .readMark => {s with pc := .writeMark, old := s.mark s.y}
  | .writeMark => {s with pc := .writeSrc, mark := Function.update s.mark s.y s.x}
  | .writeSrc =>
    {s with pc := .writeDst, out := {s.out with src :=
      if s.old = s.x then s.out.src else Function.update s.out.src s.out.len s.x}}
  | .writeDst =>
    {s with pc := .bump, out := {s.out with dst :=
      if s.old = s.x then s.out.dst else Function.update s.out.dst s.out.len s.y}}
  | .bump =>
    {s with pc := .advance, out := {s.out with len :=
      if s.old = s.x then s.out.len else (inc s.out.len)}}
  | .advance => {s with pc := .start, pos := inc s.pos}

def Halted (s : State n m) : Prop := s.pc = .start ∧ s.clear = 0 ∧ s.pos.val = m

theorem step_halted (I : Input n m) (s : State n m) (h : Halted s) : step I s = s := by
  simp [step,h.1,h.2.1,h.2.2]

def ticks (n m : ℕ) := n + 8*m

def run (I : Input n m) (s : State n m) : State n m := (step I)^[ticks n m] (boot s)

private def Output.push (r : Output n m) (u v : Fin n) : Output n m :=
  ⟨inc r.len, Function.update r.src r.len u.succ, Function.update r.dst r.len v.succ⟩

/-- Summary of the eight consecutive transitions for a single input slot. -/
private theorem round (I : Input n m) (s : State n m) (e : Fin m)
    (hp : s.pc = .start) (hc : s.clear = 0) (he : s.pos.val = e.val) :
    (step I)^[8] s =
      let u := I.src e
      let v := I.dst e
      {s with
        pc := .start, pos := inc s.pos, x := u.succ, y := v.succ
        old := s.mark v.succ, mark := Function.update s.mark v.succ u.succ
        out := if s.mark v.succ = u.succ then s.out else s.out.push u v} := by
  have hm : s.pos.val < m := he ▸ e.isLt
  have h : (⟨s.pos.val,hm⟩ : Fin m) = e := Fin.ext he
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, step, hp, hc,
    if_true, dif_pos hm, h]
  split <;> rfl

def Output.pair (r : Output n m) (i : Fin (m+1)) := (r.src i, r.dst i)

/-- The adjacency relation represented by the occupied slots. -/
def Output.graph (r : Output n m) (u v : Fin n) : Prop :=
  ∃ i, i.val < r.len.val ∧ r.pair i = (u.succ, v.succ)

/-- There are neither invalid vertex codes nor duplicate records in the
occupied prefix. No condition is imposed beyond the output cursor. -/
def Output.Simple (r : Output n m) : Prop :=
  (∀ i, i.val < r.len.val → ∃ u v : Fin n, r.pair i = (u.succ, v.succ)) ∧
  (∀ i j, i.val < r.len.val → j.val < r.len.val → r.pair i = r.pair j → i = j)

private theorem Output.push_pair (r : Output n m) (u v : Fin n) (i : Fin (m+1)) :
    (r.push u v).pair i = if i = r.len then (u.succ, v.succ) else r.pair i := by
  by_cases h : i = r.len <;> simp [h, Output.pair, Output.push]

private theorem Output.push_graph (r : Output n m) (u v : Fin n) (h : r.len.val < m)
    (x y : Fin n) : (r.push u v).graph x y ↔ r.graph x y ∨ (u = x ∧ v = y) := by
  have hlen : (r.push u v).len.val = r.len.val+1 := inc_val _ h
  constructor
  · rintro ⟨i,hi,he⟩
    rw [push_pair] at he
    split at he
    · right
      simpa using he
    · left
      exact ⟨i, by omega, he⟩
  · rintro (⟨i,hi,he⟩ | ⟨rfl,rfl⟩)
    · exact ⟨i, by omega, by rw [push_pair,if_neg (by omega),he]⟩
    · exact ⟨r.len, by omega, by rw [push_pair,if_pos rfl]⟩

private theorem Output.push_simple (r : Output n m) (u v : Fin n) (h : r.len.val < m)
    (hs : r.Simple) (hf : ¬ r.graph u v) : (r.push u v).Simple := by
  have hlen : (r.push u v).len.val = r.len.val+1 := inc_val _ h
  constructor
  · intro i hi
    rw [push_pair]
    split
    · exact ⟨u,v,rfl⟩
    · exact hs.1 i (by omega)
  · intro i j hi hj he
    rw [push_pair,push_pair] at he
    split at he <;> split at he
    · omega
    · exact (hf ⟨j,by omega,he.symm⟩).elim
    · exact (hf ⟨i,by omega,he⟩).elim
    · exact hs.2 i j (by omega) (by omega) he

private def seen (I : Input n m) (k : ℕ) (u v : Fin n) : Prop :=
  ∃ e : Fin m, e.val < k ∧ I.src e = u ∧ I.dst e = v

private theorem seen_step (I : Input n m) (e : Fin m) (u v : Fin n) :
    seen I (e.val+1) u v ↔ seen I e.val u v ∨ (I.src e = u ∧ I.dst e = v) := by
  constructor
  · rintro ⟨j,hj,h⟩
    by_cases he : j = e
    · subst j
      exact Or.inr h
    · exact Or.inl ⟨j,by omega,h⟩
  · rintro (⟨j,hj,h⟩ | h)
    · exact ⟨j,by omega,h⟩
    · exact ⟨e,by omega,h⟩

/-- The mark test must answer correctly for every label still unread.
A source number appearing twice cannot have a different source in
between. This is the only point that uses row order. -/
private def Marks (I : Input n m) (k : ℕ) (mark : Fin (n+1) → Fin (n+1)) : Prop :=
  ∀ f : Fin m, k ≤ f.val → (mark (I.dst f).succ = (I.src f).succ ↔
    seen I k (I.src f) (I.dst f))

private theorem marks_step (I : Input n m) (ho : I.Ordered) (e : Fin m)
    {mark : Fin (n+1) → Fin (n+1)} (hm : Marks I e.val mark) :
    Marks I (e.val+1) (Function.update mark (I.dst e).succ (I.src e).succ) := by
  intro f hf
  by_cases hd : I.dst f = I.dst e
  · rw [hd,Function.update_self,Fin.succ_inj]
    constructor
    · intro he
      exact ⟨e,by omega,he,rfl⟩
    · rintro ⟨j,hj,he,_⟩
      have h₁ := ho (show j ≤ e by omega)
      have h₂ := ho (show e ≤ f by omega)
      rw [he] at h₁
      exact le_antisymm h₂ h₁
  · have hne : (I.dst f).succ ≠ (I.dst e).succ := by simpa using hd
    rw [Function.update_of_ne hne, hm f (by omega),seen_step]
    simp [Ne.symm hd]

/-- After k clearing instructions the addresses n down to n-k+1
have been zeroed, regardless of the initial contents of either bank. -/
private theorem clearing (I : Input n m) (s : State n m) (k : ℕ) (hk : k ≤ n) :
    let t := (step I)^[k] (boot s)
    t.pc = .start ∧ t.clear.val + k = n ∧ t.pos.val = 0 ∧ t.out.len.val = 0 ∧
    ∀ v : Fin (n+1), t.clear.val < v.val → t.mark v = 0 := by
  induction k with
  | zero =>
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro v hv
    change n < v.val at hv
    omega
  | succ k ih =>
    obtain ⟨hp,hc,hi,hl,hm⟩ := ih (by omega)
    have hz : (0 : Fin (n+1)).val = 0 := rfl
    have hn : ((step I)^[k] (boot s)).clear ≠ 0 := by omega
    rw [Function.iterate_succ_apply']
    simp only [step,hp,if_neg hn,dec]
    refine ⟨trivial, by omega,hi,hl,?_⟩
    intro v hv
    by_cases h : v = ((step I)^[k] (boot s)).clear
    · rw [h,Function.update_self]
    · rw [Function.update_of_ne h]
      exact hm v (by omega)

private structure Ready (I : Input n m) (k : ℕ) (t : State n m) : Prop where
  pc : t.pc = .start
  clear : t.clear = 0
  pos : t.pos.val = k
  capacity : t.out.len.val ≤ k
  marks : Marks I k t.mark
  simple : t.out.Simple
  graph : ∀ u v, t.out.graph u v ↔ seen I k u v

private theorem ready_zero (I : Input n m) (s : State n m) :
    Ready I 0 ((step I)^[n] (boot s)) := by
  obtain ⟨hp,hc,hi,hl,hm⟩ := clearing I s n le_rfl
  have hz : (0 : Fin (n+1)).val = 0 := rfl
  refine ⟨hp, Fin.ext (by omega), hi, hl.le, ?_, ?_, ?_⟩
  · intro f _
    rw [hm (I.dst f).succ (by simp; omega)]
    simp [seen, Ne.symm (Fin.succ_ne_zero (I.src f))]
  · simp [Output.Simple,hl]
  · simp [Output.graph,hl,seen]

private theorem ready_round (I : Input n m) (ho : I.Ordered) (s : State n m) (e : Fin m)
    (h : Ready I e.val s) : Ready I (e.val+1) ((step I)^[8] s) := by
  have hf : s.out.len.val < m := lt_of_le_of_lt h.capacity e.isLt
  have ht := h.marks e le_rfl
  rw [round I s e h.pc h.clear h.pos]
  refine ⟨rfl, h.clear, ?_, ?_, marks_step I ho e h.marks, ?_, ?_⟩
  · exact (inc_val _ (h.pos.trans_lt e.isLt)).trans (congrArg Nat.succ h.pos)
  · dsimp only
    split
    · exact h.capacity.trans (Nat.le_succ _)
    · exact (inc_val _ hf).le.trans (Nat.succ_le_succ h.capacity)
  · dsimp only
    split
    · exact h.simple
    · rename_i hn
      exact s.out.push_simple _ _ hf h.simple (fun hg => hn (ht.mpr ((h.graph _ _).mp hg)))
  · intro u v
    dsimp only
    rw [seen_step]
    split
    · rename_i he
      rw [h.graph]
      refine ⟨Or.inl, ?_⟩
      rintro (ha | ⟨rfl,rfl⟩)
      · exact ha
      · exact ht.mp he
    · rw [Output.push_graph _ _ _ hf,h.graph]

private theorem ready_prefix (I : Input n m) (ho : I.Ordered) (s : State n m)
    (k : ℕ) (hk : k ≤ m) : Ready I k ((step I)^[n+8*k] (boot s)) := by
  induction k with
  | zero => simpa using ready_zero I s
  | succ k ih =>
    rw [show n + 8*(k+1) = 8 + (n+8*k) by omega,Function.iterate_add_apply]
    exact ready_round I ho _ ⟨k,hk⟩ (ih (by omega))

/-- The occupied prefix contains exactly one representative of each
ordered pair of endpoints of the original arcs, including self-loops. -/
theorem run_spec (I : Input n m) (ho : I.Ordered) (s : State n m) :
    Halted (run I s) ∧ (run I s).out.Simple ∧
    (run I s).out.graph = Arcs.remaining I.src I.dst ∅ := by
  have h := ready_prefix I ho s m le_rfl
  refine ⟨⟨h.pc,h.clear,h.pos⟩,h.simple,?_⟩
  funext u v
  apply propext
  exact (h.graph u v).trans (by simp [seen,Arcs.remaining])

private def PC.offset : PC → ℕ
  | .start => 0
  | .target => 1
  | .readMark => 2
  | .writeMark => 3
  | .writeSrc => 4
  | .writeDst => 5
  | .bump => 6
  | .advance => 7

/-- A proof-only clock reconstructed from the two cursors and the control. -/
private def elapsed (s : State n m) := n - s.clear.val + 8*s.pos.val + s.pc.offset

private theorem elapsed_step (I : Input n m) (s : State n m) :
    elapsed (step I s) ≤ elapsed s + 1 := by
  cases hp : s.pc <;> simp only [step,hp]
  · split
    · split <;> simp [elapsed,hp,PC.offset]
    · simp only [elapsed,hp,dec,PC.offset]
      omega
  · split <;> simp [elapsed,hp,PC.offset]
  all_goals
    simp only [elapsed,hp,inc,PC.offset]
    omega

private theorem elapsed_iterate (I : Input n m) (s : State n m) (t : ℕ) :
    elapsed ((step I)^[t] (boot s)) ≤ t := by
  induction t with
  | zero => simp [elapsed,boot,PC.offset]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (elapsed_step I _).trans (Nat.succ_le_succ ih)

/-- From the boot configuration the first halt occurs at exactly n+8m
transitions. This includes the cases of empty input and empty rows. -/
theorem halted_iff (I : Input n m) (ho : I.Ordered) (s : State n m) (t : ℕ) :
    Halted ((step I)^[t] (boot s)) ↔ ticks n m ≤ t := by
  constructor
  · rintro ⟨hp,hc,hi⟩
    have h := elapsed_iterate I s t
    simpa [elapsed,hc,hi,hp,PC.offset,ticks] using h
  · intro ht
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_comm,Function.iterate_add_apply]
    have h := (run_spec I ho s).1
    change Halted ((step I)^[k] (run I s))
    rw [Function.iterate_fixed (step_halted I _ h) k]
    exact h

open Compression

/-- Use the output graph of the RAM front end. Only the solver phase
uses the scan model. -/
noncomputable def solve (I : Input n m) (s : State n m) (k : ℕ) : Run (Fin n) :=
  let r := dfvs (run I s).out.graph k
  ⟨r.out, r.work + ticks n m⟩

/-- This front end has the same answer as the labelled scan. Its exact
transition count exceeds the earlier input-visit charge by 7m. -/
theorem solve_eq (I : Input n m) (ho : I.Ordered) (s : State n m) (k : ℕ) :
    let r := dfvsMulti I.src I.dst k
    solve I s k = ⟨r.out, r.work + 7*m⟩ := by
  simp only [solve,(run_spec I ho s).2.2,dfvsMulti_eq,Fintype.card_fin,ticks]
  congr 1
  omega

/-- The same exponent covers the RAM input transitions and the solver
scan charge, including budgets zero and one. -/
theorem solve_spec (I : Input n m) (ho : I.Ordered) (s : State n m) (k : ℕ) :
    Minimum (Arcs.remaining I.src I.dst ∅) k (solve I s k) ∧
    (solve I s k).work ≤ 2^(k*logStar k + 84*(k+1)) * (n+m) := by
  obtain ⟨hmin,hwork⟩ := multigraph I.src I.dst k
  simp only [Fintype.card_fin] at hwork
  simp only [solve,(run_spec I ho s).2.2]
  refine ⟨hmin, ?_⟩
  have hc : 8 ≤ 2^(k*logStar k + 83*(k+1)) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k*logStar k + 83*(k+1) by omega)
  have ht : ticks n m ≤ 2^(k*logStar k + 83*(k+1)) * (n+m) :=
    (show ticks n m ≤ 8*(n+m) by unfold ticks; omega).trans (Nat.mul_le_mul_right _ hc)
  refine (Nat.add_le_add hwork ht).trans ?_
  rw [← add_mul, ← two_mul, ← pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end DFVS.RamInput
