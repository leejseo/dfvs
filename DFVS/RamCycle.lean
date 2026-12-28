import DFVS.RamRows

/-!
# A bounded-word machine for the cycle test

Input vertices are labelled 0,...,n-1. The input has n and the adjacency
entry count as headers, indexed degree and deletion arrays, and one indexed
row of vertex labels per vertex. Loops, empty rows and repeated entries are
permitted. No graph predicate is used by the machine.

A transition below is one of the finitely many cases of step. Arrays use
indexed reads and single-cell writes (Function.update). An optional vertex is
zero for none and v+1 for some v. Boolean cells are zero or one. The four
scratch arrays start in blank, zero-filled memory. A row read uses a row
pointer followed by an indexed load. The DFS stack consists of a top register
and one parent cell per vertex. In particular popping never searches a list.
-/

namespace DFVS.RamCycle
open Finset Relation
variable {n : ℕ} {g : Input n} {u v : Fin n}

/-- The root cursor and stack top are registers. White vertices have
both flags clear. The ordinary cursor numbers the next entry in a row. -/
structure State (n : ℕ) where
  root : ℕ
  top : Option (Fin n)
  parent : Fin n → Option (Fin n)
  grey : Fin n → Bool
  black : Fin n → Bool
  cursor : Fin n → ℕ

def blank (n : ℕ) : State n :=
  ⟨0, none, fun _ => none, fun _ => false, fun _ => false, fun _ => 0⟩

def State.skip (s : State n) := {s with root := s.root + 1}

def State.advance (s : State n) (u : Fin n) :=
  {s with cursor := Function.update s.cursor u (s.cursor u + 1)}

def State.push (s : State n) (u : Fin n) :=
  {s with
    top := some u
    parent := Function.update s.parent u s.top
    grey := Function.update s.grey u true}

def State.pop (s : State n) (u : Fin n) :=
  {s with
    top := s.parent u
    grey := Function.update s.grey u false
    black := Function.update s.black u true}

/-- Halt with a cycle vertex or none, or continue in an updated state.
A child is pushed without advancing the parent's cursor. Once the child
is black, the parent inspects that entry again and advances. The same
convention applies to a new root. Cache each repeated load in a register.
Each case reads at most one degree, one row pointer, one row entry, one
deletion flag, one parent, two flags and a cursor, and writes at most two
array cells. -/
def step (g : Input n) (s : State n) : Option (Fin n) ⊕ State n :=
  match s.top with
  | none =>
    if h : s.root < n then
      let x : Fin n := ⟨s.root,h⟩
      if g.deleted x || s.black x then .inr s.skip else .inr (s.push x)
    else .inl none
  | some x =>
    if h : s.cursor x < g.deg x then
      let y := g.adj x ⟨s.cursor x,h⟩
      if g.deleted y || s.black y then .inr (s.advance x)
      else if s.grey y then .inl (some y)
      else .inr (s.push y)
    else .inr (s.pop x)

/-- The result includes the unused countdown. The recursion is tail-recursive. -/
def execute (g : Input n) : ℕ → State n → Option (Fin n) × ℕ
  | 0, _ => (none,0)
  | k+1, s =>
    match step g s with
    | .inl ans => (ans,k)
    | .inr t => execute g k t

def limit (g : Input n) := 3*n + g.arcs + 1

/-- First component: none for acyclic, otherwise a vertex on a cycle.
Second component: number of transitions including the halting test.
Use fuel 3*n+m+1 with the supplied m header. -/
def runFor (g : Input n) (fuel : ℕ) : Option (Fin n) × ℕ :=
  let r := execute g fuel (blank n)
  (r.1,fuel-r.2)

/-- Convenience wrapper which computes the header by summation. -/
def run (g : Input n) := runFor g (limit g)

abbrev Live (g : Input n) := Cycle.live g.graph g.removed

/-- Ghost description of the linked stack. All of the following
invariants are proof-only, including the stack and the potential. -/
inductive Stack (g : Input n) (p : Fin n → Option (Fin n)) :
    Option (Fin n) → (Fin n → Bool) → Prop
  | nil : Stack g p none (fun _ => false)
  | cons {x : Fin n} {top : Option (Fin n)} {a : Fin n → Bool} :
      Stack g p top a → a x = false → p x = top →
      (∀ y, top = some y → Live g y x) →
      Stack g p (some x) (Function.update a x true)

namespace Stack
variable {p q : Fin n → Option (Fin n)} {a : Fin n → Bool} {top : Option (Fin n)}

theorem empty (h : Stack g p none a) (v : Fin n) : a v = false := by
  cases h
  rfl

theorem head (h : Stack g p (some u) a) : a u = true := by
  cases h
  exact Function.update_self ..

theorem rest (h : Stack g p (some u) a) :
    Stack g p (p u) (Function.update a u false) := by
  cases h with
  | @cons x top b h hb hp _ =>
    rw [hp,Function.update_idem]
    have he : Function.update b u false = b := by
      rw [← hb,Function.update_eq_self]
    rwa [he]

theorem change_parent (h : Stack g p top a)
    (same : ∀ x, a x = true → q x = p x) : Stack g q top a := by
  induction h with
  | nil => exact .nil
  | @cons x top a h hx hp hedge ih =>
    refine .cons (ih ?_) hx ((same x (Function.update_self ..)).trans hp) hedge
    intro y hy
    have he : y ≠ x := by rintro rfl; simp_all
    exact same y (by rwa [Function.update_of_ne he])

theorem path (h : Stack g p top a) (hv : a v = true) :
    ∀ x, top = some x → ReflTransGen (Live g) v x := by
  induction h with
  | nil => contradiction
  | @cons x top a h hx hp hedge ih =>
    intro y hy
    cases hy
    by_cases he : v = x
    · subst v
      exact .refl
    rw [Function.update_of_ne he] at hv
    cases ht : top with
    | none => rw [ht] at h; simp [h.empty v] at hv
    | some z => exact (ih hv z ht).tail (hedge z ht)

end Stack

/-- Black vertices form a forward-closed acyclic set.
Every scanned row entry points to a deleted or black vertex. -/
structure Valid (g : Input n) (s : State n) : Prop where
  root : s.root ≤ n
  cur : ∀ u, s.cursor u ≤ g.deg u
  stack : Stack g s.parent s.top s.grey
  separate : ∀ u, s.black u = true → s.grey u = false
  seen : ∀ u : Fin n, u.val < s.root → g.deleted u = false → s.black u = true
  live : ∀ u, s.grey u = true → g.deleted u = false
  closed : ∀ u v, s.black u = true → Live g u v → s.black v = true
  safe : ∀ u, s.black u = true → ¬ Pos g.graph g.removed u u
  scanned : ∀ u, ∀ j : Fin (g.deg u), j.val < s.cursor u →
    g.deleted (g.adj u j) = false → s.black (g.adj u j) = true

theorem valid_blank (g : Input n) : Valid g (blank n) := by
  refine ⟨?_,?_,.nil,?_,?_,?_,?_,?_,?_⟩ <;> simp [blank]

variable {s t : State n}

namespace Valid

theorem skip (h : Valid g s) (hr : s.root < n)
    (hc : g.deleted ⟨s.root,hr⟩ = true ∨ s.black ⟨s.root,hr⟩ = true) :
    Valid g s.skip := by
  refine ⟨hr,h.cur,h.stack,h.separate,?_,h.live,h.closed,h.safe,h.scanned⟩
  intro v hv hd
  change v.val < s.root+1 at hv
  by_cases he : v.val = s.root
  · have eq : v = ⟨s.root,hr⟩ := Fin.ext he
    subst v
    exact hc.resolve_left (by simp [hd])
  exact h.seen v (by omega) hd

theorem advance (h : Valid g s) (hj : s.cursor u < g.deg u)
    (hc : g.deleted (g.adj u ⟨s.cursor u,hj⟩) = true ∨
      s.black (g.adj u ⟨s.cursor u,hj⟩) = true) :
    Valid g (s.advance u) := by
  refine ⟨h.root,?_,h.stack,h.separate,h.seen,h.live,h.closed,h.safe,?_⟩
  · intro x
    by_cases he : x = u
    · subst x
      simpa [State.advance] using hj
    simpa [State.advance,Function.update_of_ne he] using h.cur x
  intro x j hj' hd
  by_cases he : x = u
  · subst x
    simp only [State.advance,Function.update_self] at hj'
    by_cases hj'' : j.val = s.cursor u
    · have eq : j = ⟨s.cursor u,hj⟩ := Fin.ext hj''
      subst j
      exact hc.resolve_left (by simp [hd])
    exact h.scanned u j (by omega) hd
  simp only [State.advance,Function.update_of_ne he] at hj'
  exact h.scanned x j hj' hd

theorem push (h : Valid g s) (hb : s.black u = false) (hg : s.grey u = false)
    (hd : g.deleted u = false) (edge : ∀ v, s.top = some v → Live g v u) :
    Valid g (s.push u) := by
  refine ⟨h.root,h.cur,.cons (h.stack.change_parent ?_) hg
    (Function.update_self ..) edge,?_,h.seen,?_,h.closed,h.safe,h.scanned⟩
  · intro x hx
    apply Function.update_of_ne
    rintro rfl
    simp [hg] at hx
  · intro x hx
    change s.black x = true at hx
    have he : x ≠ u := by rintro rfl; simp [hb] at hx
    simpa [State.push,Function.update_of_ne he] using h.separate x hx
  · intro x hx
    by_cases he : x = u
    · exact he.symm ▸ hd
    simp only [State.push,Function.update_of_ne he] at hx
    exact h.live x hx

theorem pop (h : Valid g s) (ht : s.top = some u) (hc : g.deg u ≤ s.cursor u) :
    Valid g (s.pop u) := by
  have st := h.stack
  rw [ht] at st
  have out : ∀ v, Live g u v → s.black v = true := by
    rintro v ⟨_,⟨j,rfl⟩,hv⟩
    exact h.scanned u j (lt_of_lt_of_le j.isLt hc) ((g.survives _).mp hv)
  have reach : ∀ v, Pos g.graph g.removed u v → s.black v = true := by
    intro v hp
    induction hp with
    | single e => exact out _ e
    | tail _ e ih => exact h.closed _ _ ih e
  have mono : ∀ v, s.black v = true → (s.pop u).black v = true := by
    intro v hv
    by_cases he : v = u
    · simp [State.pop,he]
    simp [State.pop,Function.update_of_ne he,hv]
  refine ⟨h.root,h.cur,st.rest,?_,fun x hx hd => mono x (h.seen x hx hd),
    ?_,?_,?_,fun x j hj hd => mono _ (h.scanned x j hj hd)⟩
  · intro x hx
    by_cases he : x = u
    · simp [State.pop,he]
    simp only [State.pop,Function.update_of_ne he] at hx ⊢
    exact h.separate _ hx
  · intro x hx
    by_cases he : x = u
    · simp [State.pop,he] at hx
    simp only [State.pop,Function.update_of_ne he] at hx
    exact h.live _ hx
  · intro x v hx e
    apply mono
    by_cases he : x = u
    · subst x
      exact out _ e
    simp only [State.pop,Function.update_of_ne he] at hx
    exact h.closed _ _ hx e
  · intro x hx hp
    by_cases he : x = u
    · subst x
      have := h.separate _ (reach u hp)
      simp [st.head] at this
    simp only [State.pop,Function.update_of_ne he] at hx
    exact h.safe x hx hp

theorem finish (h : Valid g s) (hr : n ≤ s.root) : FVS g.graph g.removed := by
  intro x hx
  exact h.safe x (h.seen x (lt_of_lt_of_le x.isLt hr) ((g.survives _).mp hx.left)) hx

theorem back (h : Valid g s) (ht : s.top = some u) (hv : s.grey v = true)
    (e : Live g u v) : Pos g.graph g.removed v v := by
  rcases reflTransGen_iff_eq_or_transGen.mp (h.stack.path hv u ht) with rfl | hp
  · exact .single e
  · exact hp.tail e

end Valid

/-- One credit per uninspected entry, two for a white vertex, one
for a grey vertex. Deleted vertices may carry unused credits. -/
def cell (g : Input n) (s : State n) (v : Fin n) :=
  (g.deg v - s.cursor v) + (if s.black v then 0 else if s.grey v then 1 else 2)

def potential (g : Input n) (s : State n) :=
  (n - s.root) + ∑ v, cell g s v

theorem initial (g : Input n) : potential g (blank n) + 1 = limit g := by
  simp [limit,potential,cell,blank,Finset.sum_add_distrib,Input.arcs]
  omega

theorem decrease_cell (hr : t.root = s.root) (hu : cell g t u < cell g s u)
    (he : ∀ v, v ≠ u → cell g t v = cell g s v) :
    potential g t < potential g s := by
  unfold potential
  rw [hr]
  apply Nat.add_lt_add_left
  exact sum_lt_sum (fun v _ => by
    by_cases hv : v = u
    · exact hv.symm ▸ hu.le
    exact (he v hv).le) ⟨u,mem_univ u,hu⟩

theorem skip_lt (g : Input n) (hr : s.root < n) :
    potential g s.skip < potential g s := by
  unfold potential
  change n - (s.root+1) + ∑ v, cell g s v < _
  omega

theorem advance_lt (hc : s.cursor u < g.deg u) :
    potential g (s.advance u) < potential g s := by
  apply decrease_cell (u := u)
  · rfl
  · simp only [cell,State.advance,Function.update_self]
    apply Nat.add_lt_add_right
    omega
  · intro v hv
    simp [cell,State.advance,Function.update_of_ne hv]
    rfl

theorem push_lt (g : Input n) (hb : s.black u = false) (hg : s.grey u = false) :
    potential g (s.push u) < potential g s := by
  apply decrease_cell (u := u)
  · rfl
  · simp [cell,State.push,hb,hg]
  · intro v hv
    simp [cell,State.push,Function.update_of_ne hv]

theorem pop_lt (h : Valid g s) (ht : s.top = some u) :
    potential g (s.pop u) < potential g s := by
  have st := h.stack
  rw [ht] at st
  have hb : s.black u = false := Bool.eq_false_iff.mpr fun hb => by
    have := h.separate u hb
    simp [st.head] at this
  apply decrease_cell (u := u)
  · rfl
  · simp [cell,State.pop,hb,st.head]
  · intro v hv
    simp [cell,State.pop,Function.update_of_ne hv]

def Answer (g : Input n) : Option (Fin n) → Prop
  | none => FVS g.graph g.removed
  | some v => Pos g.graph g.removed v v

def Progress (g : Input n) (s : State n) : Option (Fin n) ⊕ State n → Prop
  | .inl ans => Answer g ans
  | .inr t => Valid g t ∧ potential g t < potential g s

theorem Valid.progress (h : Valid g s) : Progress g s (step g s) := by
  unfold step
  cases ht : s.top with
  | none =>
    dsimp only
    split
    next hr =>
      split
      next hc => exact ⟨h.skip hr (Bool.or_eq_true_iff.mp hc),skip_lt _ hr⟩
      next hc =>
        simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at hc
        have st := h.stack
        rw [ht] at st
        exact ⟨h.push hc.2 (st.empty _) hc.1 (by simp [ht]),push_lt _ hc.2 (st.empty _)⟩
    next hr => exact h.finish (le_of_not_gt hr)
  | some x =>
    dsimp only
    split
    next hj =>
      split
      next hc => exact ⟨h.advance hj (Bool.or_eq_true_iff.mp hc),advance_lt hj⟩
      next hc =>
        simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at hc
        have st := h.stack
        rw [ht] at st
        have e : Live g x (g.adj x ⟨s.cursor x,hj⟩) :=
          ⟨(g.survives _).mpr (h.live x st.head),⟨_,rfl⟩,(g.survives _).mpr hc.1⟩
        split
        next hg => exact h.back ht hg e
        next hg =>
          have hw := Bool.eq_false_iff.mpr hg
          refine ⟨h.push hc.2 hw hc.1 ?_,push_lt _ hc.2 hw⟩
          intro y hy
          have := Option.some.inj (hy.symm.trans ht)
          exact this.symm ▸ e
    next hj => exact ⟨h.pop ht (le_of_not_gt hj),pop_lt h ht⟩

/-- Exact transition count, recording validity at every visited state.
The absence of a zero-step constructor excludes exhaustion of fuel. -/
inductive Runs (g : Input n) : State n → Option (Fin n) → ℕ → Prop
  | halt {s a} : Valid g s → step g s = .inl a → Runs g s a 1
  | more {s t a k} : Valid g s → step g s = .inr t → Runs g t a k → Runs g s a (k+1)

theorem execute_spec (h : Valid g s) (k : ℕ) (hpot : potential g s < k) :
    Answer g (execute g k s).1 ∧ (execute g k s).2 < k ∧
    Runs g s (execute g k s).1 (k - (execute g k s).2) := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    have hp := h.progress
    rw [execute]
    cases he : step g s with
    | inl a =>
      rw [he] at hp
      dsimp only
      rw [show k + 1 - k = 1 by omega]
      exact ⟨hp,by omega,.halt h he⟩
    | inr t =>
      rw [he] at hp
      change Valid g t ∧ potential g t < potential g s at hp
      obtain ⟨ha,hk,hr⟩ := ih hp.1 (by omega)
      dsimp only
      rw [show k + 1 - (execute g k t).2 = (k - (execute g k t).2) + 1 by omega]
      exact ⟨ha,by omega,.more h he hr⟩

theorem run_trace (g : Input n) :
    Answer g (run g).1 ∧ Runs g (blank n) (run g).1 (run g).2 := by
  have h := execute_spec (valid_blank g) (limit g) (by have := initial g; omega)
  exact ⟨h.1,h.2.2⟩

theorem run_spec (g : Input n) :
    ((run g).1 = none ↔ FVS g.graph g.removed) ∧
    (∀ v, (run g).1 = some v → Pos g.graph g.removed v v) ∧
    (run g).2 ≤ 3*n + g.arcs + 1 := by
  have h := (run_trace g).1
  refine ⟨?_,?_,Nat.sub_le _ _⟩
  · cases e : (run g).1 with
    | none =>
      rw [e] at h
      exact iff_of_true rfl h
    | some x =>
      rw [e] at h
      exact iff_of_false (by simp) (fun f => f x h)
  · intro v hv
    rw [hv] at h
    exact h

theorem runFor_spec (g : Input n) {m : ℕ} (hm : m = g.arcs) :
    ((runFor g (3*n+m+1)).1 = none ↔ FVS g.graph g.removed) ∧
    (∀ v, (runFor g (3*n+m+1)).1 = some v → Pos g.graph g.removed v v) ∧
    (runFor g (3*n+m+1)).2 ≤ 3*n + m + 1 := by
  subst m
  exact run_spec g

/-! ## Clocked execution and word bounds

The step count in runFor is the first time that the transition function
enters the halting control state. The control tag and all the flags are
bits. Vertex and parent codes range from 0 through n by their types.
Only the root and row cursors have unrestricted types in State. -/

def tick (g : Input n) : Option (Fin n) ⊕ State n → Option (Fin n) ⊕ State n
  | .inl a => .inl a
  | .inr s => step g s

theorem Runs.first {a : Option (Fin n)} {k : ℕ} (h : Runs g s a k) :
    (tick g)^[k] (.inr s) = .inl a ∧
    ∀ i, i < k → ∃ t, (tick g)^[i] (.inr s) = .inr t := by
  induction h with
  | halt _ he =>
    refine ⟨he,fun i hi => ?_⟩
    rw [show i = 0 by omega]
    exact ⟨_,rfl⟩
  | more _ he _ ih =>
    constructor
    · rw [Function.iterate_succ_apply,tick,he]
      exact ih.1
    · rintro (_|i) hi
      · exact ⟨_,rfl⟩
      rw [Function.iterate_succ_apply,tick,he]
      exact ih.2 i (by omega)

theorem runFor_trace (g : Input n) {m : ℕ} (hm : m = g.arcs) :
    let result := runFor g (3*n+m+1)
    (tick g)^[result.2] (.inr (blank n)) = .inl result.1 ∧
    ∀ i, i < result.2 → ∃ t, (tick g)^[i] (.inr (blank n)) = .inr t := by
  subst m
  exact (run_trace g).2.first

theorem tick_valid (i : ℕ) (he : (tick g)^[i] (.inr (blank n)) = .inr s) :
    Valid g s := by
  induction i generalizing s with
  | zero =>
    cases he
    exact valid_blank _
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at he
    cases ht : (tick g)^[i] (.inr (blank n)) with
    | inl a =>
      rw [ht,tick] at he
      contradiction
    | inr t =>
      rw [ht,tick] at he
      have hp := (ih ht).progress
      rw [he] at hp
      exact hp.1

theorem tick_bounds (i : ℕ) (he : (tick g)^[i] (.inr (blank n)) = .inr s) :
    s.root ≤ n ∧ ∀ u, s.cursor u ≤ g.deg u ∧ g.deg u ≤ g.arcs := by
  have h := tick_valid i he
  exact ⟨h.root,fun u => ⟨h.cur u,g.degree_le u⟩⟩

/-! ## Initialization from arbitrary scratch contents

Boot resets the two registers and starts a countdown at n. Each clear
transition writes four zero words at the same vertex index, then decrements
the countdown. The countdown and every address are bounded by n. -/

abbrev Init (n : ℕ) := Fin (n+1) × State n

def boot (s : State n) : Init n := (Fin.last n,{s with root := 0, top := none})

def State.clear (s : State n) (u : Fin n) : State n :=
  {s with
    parent := Function.update s.parent u none
    grey := Function.update s.grey u false
    black := Function.update s.black u false
    cursor := Function.update s.cursor u 0}

def clearTick (x : Init n) : Init n :=
  if h : x.1.val = 0 then x
  else
    let u : Fin n := ⟨x.1.val-1,by omega⟩
    (u.castSucc,x.2.clear u)

private def Ready (i : ℕ) (s : State n) :=
  s.root = 0 ∧ s.top = none ∧
  ∀ v : Fin n, i ≤ v.val →
    s.parent v = none ∧ s.grey v = false ∧ s.black v = false ∧ s.cursor v = 0

private theorem Ready.next {i : ℕ} (h : Ready (i+1) s) (hi : i < n) :
    Ready i (s.clear ⟨i,hi⟩) := by
  refine ⟨h.1,h.2.1,?_⟩
  intro v hv
  by_cases he : v = ⟨i,hi⟩
  · simp [he,State.clear]
  have hn : v.val ≠ i := fun e => he (Fin.ext e)
  simpa [State.clear,Function.update_of_ne he] using h.2.2 v (by omega)

private theorem Ready.done (h : Ready 0 s) : s = blank n := by
  have hp : s.parent = fun _ => none := funext fun v => (h.2.2 v (Nat.zero_le _)).1
  have hg : s.grey = fun _ => false := funext fun v => (h.2.2 v (Nat.zero_le _)).2.1
  have hb : s.black = fun _ => false := funext fun v => (h.2.2 v (Nat.zero_le _)).2.2.1
  have hc : s.cursor = fun _ => 0 := funext fun v => (h.2.2 v (Nat.zero_le _)).2.2.2
  calc
    s = ⟨s.root,s.top,s.parent,s.grey,s.black,s.cursor⟩ := rfl
    _ = blank n := by rw [h.1,h.2.1,hp,hg,hb,hc]; rfl

private theorem Ready.iterate {i : ℕ} (hi : i ≤ n) (h : Ready i s) :
    clearTick^[i] (⟨i,Nat.lt_succ_of_le hi⟩,s) = (0,blank n) := by
  induction i generalizing s with
  | zero =>
    rw [h.done]
    rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have hx : clearTick (⟨i+1,Nat.lt_succ_of_le hi⟩,s) =
        (⟨i,Nat.lt_succ_of_le (Nat.le_of_lt hi)⟩,s.clear ⟨i,hi⟩) := by
      simp only [clearTick,Nat.succ_ne_zero,dif_neg,not_false_eq_true]
      rfl
    rw [hx]
    exact ih (by omega) (h.next hi)

theorem clear_spec (s : State n) :
    clearTick^[n] (boot s) = (0,blank n) := by
  exact Ready.iterate (s := (boot s).2) le_rfl ⟨rfl,rfl,fun v hv => by omega⟩

/-- Clearing can only decrease the stored cursor words. -/
theorem clear_bounds (s : State n) (i : ℕ) :
    (clearTick^[i] (boot s)).2.root = 0 ∧
    ∀ v, (clearTick^[i] (boot s)).2.cursor v ≤ s.cursor v := by
  induction i with
  | zero => exact ⟨rfl,fun _ => le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    unfold clearTick
    split
    · exact ih
    · refine ⟨ih.1,fun v => ?_⟩
      simp only [State.clear,Function.update_apply]
      split
      · exact Nat.zero_le _
      · exact ih.2 v

/-- With one register reset and n clear transitions the machine works
from arbitrary scratch memory. The subsequent first halt has precisely
the answer and transition count reported by runFor. -/
theorem initialized_trace (g : Input n) {m : ℕ} (hm : m = g.arcs) (s : State n) :
    let result := runFor g (3*n+m+1)
    let start := (clearTick^[n] (boot s)).2
    (tick g)^[result.2] (.inr start) = .inl result.1 ∧
    (∀ i, i < result.2 → ∃ t, (tick g)^[i] (.inr start) = .inr t) ∧
    1 + n + result.2 ≤ 4*n + m + 2 := by
  dsimp only
  rw [clear_spec]
  have ht := runFor_trace g hm
  have hc := (runFor_spec g hm).2.2
  exact ⟨ht.1,ht.2,by omega⟩

end DFVS.RamCycle
