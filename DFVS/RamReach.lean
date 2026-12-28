import DFVS.ReachScan
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option

/-!
# A bounded-word machine for reachability

There are n vertices and m input cells. Each address is a vertex or a
cell index. A nullable address has one additional value. The instructions
below have a fixed finite list of tags with at most three word operands.
Input rows and the seed list are linked chains. The output bit table is
cleared explicitly, and a stack uses one next pointer per vertex.

Time here is iteration count of the deterministic transition function,
not a counter returned by the graph search. The input layout is part of
the interface. No step evaluates a proposition about reachability or
performs a list or finite-set operation.
-/

namespace DFVS.RamReach
open Function Finset

variable {n m : ℕ}

abbrev Ptr (m : ℕ) := Option (Fin m)

/-- Read-only memory, with separate banks for heads, links, targets and
the deletion mask. A null pointer terminates a chain. -/
structure Input (n m : ℕ) where
  seed : Ptr m
  row : Fin n → Ptr m
  next : Fin m → Ptr m
  dest : Fin m → Fin n
  gone : Fin n → Bool

/-- The top pointer is a register. Both mutable arrays have length n. -/
structure Work (n : ℕ) where
  mark : Fin n → Bool
  link : Fin n → Ptr n
  top : Ptr n

/-- After consuming a chain, resume the outer seed loop in positive
mode or pop another stack entry in ordinary mode. -/
inductive Resume (m : ℕ)
  | stack
  | seeds (p : Ptr m)

/-- Instruction location and live registers. No instruction holds a
list, an unbounded natural number, or an arbitrary continuation. -/
inductive PC (n m : ℕ)
  | reset (pos : Bool) (i : Fin (n+1))
  | clear (pos : Bool) (i : Fin n)
  | start (pos : Bool)
  | seed (p : Ptr m)
  | seedRead (p : Fin m)
  | seedNext (p : Fin m) (u : Fin n)
  | seedTest (q : Ptr m) (u : Fin n)
  | seedRow (q : Ptr m) (u : Fin n)
  | scan (b : Resume m) (p : Ptr m)
  | fetch (b : Resume m) (p : Fin m)
  | testGone (b : Resume m) (p : Fin m) (v : Fin n)
  | testMark (b : Resume m) (p : Fin m) (v : Fin n)
  | setMark (b : Resume m) (p : Fin m) (v : Fin n)
  | setLink (b : Resume m) (p : Fin m) (v : Fin n)
  | setTop (b : Resume m) (p : Fin m) (v : Fin n)
  | advance (b : Resume m) (p : Fin m)
  | resume (b : Resume m)
  | pop
  | unlink (v : Fin n)
  | row (v : Fin n)
  | halt

abbrev Config (n m : ℕ) := PC n m × Work n

/-- One instruction performs a register operation, one indexed write,
or a branch with at most one indexed read. The only arithmetic is a
guarded decrement on a counter initially equal to n. -/
def step (a : Input n m) : Config n m → Config n m
  | (.reset pos i, w) =>
    if h : i.val = 0 then (.start pos, w)
    else (.clear pos ⟨i.val-1, by omega⟩, w)
  | (.clear pos i, w) =>
    (.reset pos i.castSucc, {w with mark := update w.mark i false})
  | (.start true, w) => (.seed a.seed, w)
  | (.start false, w) => (.scan .stack a.seed, w)
  | (.seed none, w) => (.pop, w)
  | (.seed (some p), w) => (.seedRead p, w)
  | (.seedRead p, w) => (.seedNext p (a.dest p), w)
  | (.seedNext p u, w) => (.seedTest (a.next p) u, w)
  | (.seedTest q u, w) => (if a.gone u then .seed q else .seedRow q u, w)
  | (.seedRow q u, w) => (.scan (.seeds q) (a.row u), w)
  | (.scan b none, w) => (.resume b, w)
  | (.scan b (some p), w) => (.fetch b p, w)
  | (.fetch b p, w) => (.testGone b p (a.dest p), w)
  | (.testGone b p v, w) => (if a.gone v then .advance b p else .testMark b p v, w)
  | (.testMark b p v, w) => (if w.mark v then .advance b p else .setMark b p v, w)
  | (.setMark b p v, w) => (.setLink b p v, {w with mark := update w.mark v true})
  | (.setLink b p v, w) => (.setTop b p v, {w with link := update w.link v w.top})
  | (.setTop b p v, w) => (.advance b p, {w with top := some v})
  | (.advance b p, w) => (.scan b (a.next p), w)
  | (.resume .stack, w) => (.pop, w)
  | (.resume (.seeds q), w) => (.seed q, w)
  | (.pop, w) => (match w.top with | none => .halt | some v => .unlink v, w)
  | (.unlink v, w) => (.row v, {w with top := w.link v})
  | (.row v, w) => (.scan .stack (a.row v), w)
  | (.halt, w) => (.halt, w)

/-- An input chain encodes a list in its given order, with repetitions
allowed. This relation and all subsequent lists occur only in proofs. -/
inductive Chain (a : Input n m) : Ptr m → List (Fin n) → Prop
  | nil : Chain a none []
  | cons (p : Fin m) {L : List (Fin n)} (h : Chain a (a.next p) L) :
    Chain a (some p) (a.dest p :: L)

structure Represents (a : Input n m) (A : Fin n → List (Fin n)) (X : Finset (Fin n))
    (S : List (Fin n)) : Prop where
  seed : Chain a a.seed S
  row : ∀ u, Chain a (a.row u) (A u)
  gone : ∀ v, a.gone v = true ↔ v ∈ X

private inductive Stack (link : Fin n → Ptr n) : Ptr n → List (Fin n) → Prop
  | nil : Stack link none []
  | cons (v : Fin n) {L : List (Fin n)} (h : Stack link (link v) L) :
    Stack link (some v) (v :: L)

private structure Matches (w : Work n) (s : Scan.State (Fin n)) : Prop where
  marks : ∀ v, w.mark v = true ↔ v ∈ s.seen
  stack : Stack w.link w.top s.todo

private def Within (a : Input n m) (x y : Config n m) (b : ℕ) : Prop :=
  ∃ t ≤ b, (step a)^[t] x = y

variable {a : Input n m} {A : Fin n → List (Fin n)} {X : Finset (Fin n)}
  {S L : List (Fin n)} {s : Scan.State (Fin n)} {w : Work n} {p : Ptr m}
  {x y z : Config n m} {i j : ℕ}

private theorem Within.refl (x : Config n m) (i : ℕ) : Within a x x i :=
  ⟨0, Nat.zero_le _, rfl⟩

private theorem Within.tick (h : Within a (step a x) y i) : Within a x y (i+1) := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t+1,Nat.succ_le_succ ht,he⟩

private theorem Within.trans (h : Within a x y i) (h' : Within a y z j) :
    Within a x z (i+j) := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := h'
  exact ⟨v+u,by omega,by rw [iterate_add_apply,eu,ev]⟩

private theorem Within.mono (h : Within a x y i) (h' : i ≤ j) : Within a x y j := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,ht.trans h',he⟩

private theorem Stack.write {link : Fin n → Ptr n} {head q : Ptr n} {v : Fin n}
    (h : Stack link head L) (hn : v ∉ L) : Stack (update link v q) head L := by
  induction h with
  | nil => exact .nil
  | cons u h ih =>
    refine Stack.cons _ ?_
    rw [update_of_ne (show u ≠ v from fun e => hn (by simp [e]))]
    exact ih (fun m => hn (List.mem_cons_of_mem _ m))

private def put (w : Work n) (v : Fin n) : Work n :=
  ⟨update w.mark v true, update w.link v w.top, some v⟩

private theorem put_ok (h : Matches w s) (hs : Scan.Valid s) {v : Fin n}
    (hx : v ∉ X) (hm : v ∉ s.seen) :
    Matches (put w v) (Scan.offer X s v) := by
  rw [Scan.offer, if_pos ⟨hx,hm⟩]
  constructor
  · intro u
    by_cases e : u = v
    · subst u
      simp [put]
    simp [put, e, h.marks]
  · change Stack (update w.link v w.top) (some v) (v :: s.todo)
    apply Stack.cons
    rw [update_self]
    exact h.stack.write (fun ht => hm (hs.2 _ ht))

private def back (b : Resume m) : PC n m :=
  match b with
  | .stack => .pop
  | .seeds q => .seed q

/-- Four instructions for a deleted target, five for an already visited
target and eight for the complete mark and push sequence. -/
private theorem offer_steps (ha : Represents a A X S) (h : Matches w s)
    (hs : Scan.Valid s) (b : Resume m) (c : Fin m) :
    ∃ w', Matches w' (Scan.offer X s (a.dest c)) ∧
      Within a (.scan b (some c), w) (.scan b (a.next c), w') 8 := by
  by_cases hx : a.dest c ∈ X
  · refine ⟨w, by simpa [Scan.offer,hx] using h, ?_⟩
    apply Within.tick
    apply Within.tick
    apply Within.tick
    simp only [step, (ha.gone _).mpr hx, ↓reduceIte]
    apply Within.tick
    exact Within.refl _ _
  have dx := mt (ha.gone _).mp hx
  by_cases hm : a.dest c ∈ s.seen
  · refine ⟨w, by simpa [Scan.offer,hm] using h, ?_⟩
    apply Within.tick
    apply Within.tick
    apply Within.tick
    apply Within.tick
    simp [step, dx, (h.marks _).mpr hm]
    apply Within.tick
    exact Within.refl _ _
  refine ⟨put w (a.dest c), put_ok h hs hx hm, ?_⟩
  apply Within.tick
  apply Within.tick
  apply Within.tick
  apply Within.tick
  simp [step, dx, mt (h.marks _).mp hm]
  apply Within.tick
  apply Within.tick
  apply Within.tick
  apply Within.tick
  exact Within.refl _ _

private theorem scan_steps (ha : Represents a A X S) (chain : Chain a p L)
    (h : Matches w s) (hs : Scan.Valid s) (b : Resume m) :
    ∃ w', Matches w' (Scan.push X L s).1 ∧
      Within a (.scan b p, w) (back b, w') (8*L.length+2) := by
  induction chain generalizing w s with
  | nil =>
    refine ⟨w,h,?_⟩
    apply Within.tick
    apply Within.tick
    cases b <;> exact Within.refl _ _
  | @cons c L _ ih =>
    obtain ⟨w₁,h₁,r₁⟩ := offer_steps ha h hs b c
    obtain ⟨w₂,h₂,r₂⟩ := ih h₁ (Scan.offer_spec hs X _).1
    refine ⟨w₂,h₂,(r₁.trans r₂).mono ?_⟩
    rw [List.length_cons]
    omega

/-- The seed loop for positive walks pushes successors before the first
pop. Distinct rows may contain common targets. -/
private theorem seed_steps (ha : Represents a A X S) (chain : Chain a p L)
    (h : Matches w s) (hs : Scan.Valid s) :
    ∃ w', Matches w' (Scan.pushFirst A X L s).1 ∧
      Within a (.seed p, w) (.pop, w') (8*(Scan.pushFirst A X L s).2+1) := by
  induction chain generalizing w s with
  | nil =>
    refine ⟨w,h,?_⟩
    apply Within.tick
    exact Within.refl _ _
  | @cons c L _ ih =>
    by_cases hx : a.dest c ∈ X
    · obtain ⟨w₁,h₁,r₁⟩ := ih h hs
      have r : Within a (.seed (some c),w) (.seed (a.next c),w) 4 := by
        apply Within.tick
        apply Within.tick
        apply Within.tick
        apply Within.tick
        simp only [step,(ha.gone _).mpr hx, ↓reduceIte]
        exact Within.refl _ _
      simp only [Scan.pushFirst,if_pos hx]
      exact ⟨w₁,h₁,(r.trans r₁).mono (by omega)⟩
    have r : Within a (.seed (some c),w)
        (.scan (.seeds (a.next c)) (a.row (a.dest c)),w) 5 := by
      apply Within.tick
      apply Within.tick
      apply Within.tick
      apply Within.tick
      simp [step,mt (ha.gone _).mp hx]
      apply Within.tick
      exact Within.refl _ _
    obtain ⟨w₁,h₁,r₁⟩ := scan_steps ha (ha.row (a.dest c)) h hs (.seeds (a.next c))
    obtain ⟨hv,_,_,hc⟩ := Scan.push_spec hs X (A (a.dest c))
    obtain ⟨w₂,h₂,r₂⟩ := ih h₁ hv
    simp only [Scan.pushFirst,if_neg hx,hc]
    exact ⟨w₂,h₂,((r.trans r₁).trans r₂).mono (by omega)⟩

private theorem unstack {link : Fin n → Ptr n} {head : Ptr n} {v : Fin n}
    (h : Stack link head (v :: L)) : head = some v ∧ Stack link (link v) L := by
  cases h with
  | cons _ h => exact ⟨rfl,h⟩

private theorem pop_nil {B : Finset (Fin n)} (h : Matches w ⟨B,[]⟩) :
    Within a (.pop,w) (.halt,w) 1 := by
  have e : w.top = none := by
    have aux {l : Fin n → Ptr n} {p : Ptr n} (hs : Stack l p []) : p = none := by
      cases hs
      rfl
    exact aux h.stack
  apply Within.tick
  rw [step,e]
  exact Within.refl _ _

private theorem visit_steps (ha : Represents a A X S) (h : Matches w s)
    (hi : Scan.Inv A X L s) (fuel : ℕ) (hf : n ≤ (Scan.done s).card + fuel) :
    ∃ w', (∀ v, w'.mark v = true ↔ v ∈ (Scan.visit A X fuel s).seen) ∧
      Within a (.pop,w) (.halt,w') (8*(Scan.visit A X fuel s).scans+1) := by
  induction fuel generalizing w s with
  | zero =>
    rcases s with ⟨B,_|⟨u,t⟩⟩
    · exact ⟨w,h.marks,pop_nil h⟩
    obtain ⟨_,_,hu,_⟩ := Scan.advance hi
    have hc := card_le_univ (insert u (Scan.done ⟨B,u::t⟩))
    rw [card_insert_of_notMem hu, Fintype.card_fin] at hc
    omega
  | succ fuel ih =>
    rcases s with ⟨B,_|⟨u,t⟩⟩
    · exact ⟨w,h.marks,pop_nil h⟩
    obtain ⟨e,ht⟩ := unstack h.stack
    let w₀ := {w with top := w.link u}
    have r₀ : Within a (.pop,w) (.scan .stack (a.row u),w₀) 3 := by
      apply Within.tick
      rw [step,e]
      apply Within.tick
      apply Within.tick
      exact Within.refl _ _
    have m₀ : Matches w₀ ⟨B,t⟩ := ⟨h.marks,ht⟩
    have v₀ : Scan.Valid ⟨B,t⟩ :=
      ⟨(List.nodup_cons.mp hi.valid.1).2,fun v hv => hi.valid.2 v (List.mem_cons_of_mem _ hv)⟩
    obtain ⟨w₁,h₁,r₁⟩ := scan_steps ha (ha.row u) m₀ v₀ .stack
    obtain ⟨hi',he,hn,hc⟩ := Scan.advance hi
    obtain ⟨w₂,h₂,r₂⟩ := ih h₁ hi' (by rw [he,card_insert_of_notMem hn]; omega)
    refine ⟨w₂,h₂,((r₀.trans r₁).trans r₂).mono ?_⟩
    rw [Scan.visit]
    simp only [hc]
    omega

/-- The output and the stack can use arbitrary initial contents. Clearing
a single mark requires one decrement and one write. -/
private theorem clear_steps (pos : Bool) (w : Work n) (i : Fin (n+1))
    (h : ∀ v : Fin n, i.val ≤ v.val → w.mark v = false) (ht : w.top = none) :
    ∃ w', Matches w' ⟨∅,[]⟩ ∧ Within a (.reset pos i,w) (.start pos,w') (2*i.val+1) := by
  rcases i with ⟨i,hi⟩
  induction i generalizing w with
  | zero =>
    refine ⟨w,⟨?_,?_⟩,?_⟩
    · intro v
      simp [h v (Nat.zero_le _)]
    · rw [ht]
      exact .nil
    apply Within.tick
    rw [step, dif_pos rfl]
    exact Within.refl _ _
  | succ i ih =>
    let v : Fin n := ⟨i, by omega⟩
    let w₁ := {w with mark := update w.mark v false}
    have r : Within a (.reset pos ⟨i+1,hi⟩,w) (.reset pos v.castSucc,w₁) 2 := by
      apply Within.tick
      rw [step,dif_neg (Nat.succ_ne_zero i)]
      apply Within.tick
      exact Within.refl _ _
    have hz : ∀ u : Fin n, i ≤ u.val → w₁.mark u = false := by
      intro u hu
      by_cases e : u = v
      · subst u
        simp [w₁]
      have hne : u.val ≠ i := fun he => e (Fin.ext he)
      exact (update_of_ne e _ _).trans (h _ (by simp; omega))
    obtain ⟨w₂,m₂,r₂⟩ := ih w₁ ht (by omega) hz
    exact ⟨w₂,m₂,(r.trans r₂).mono (by simp; omega)⟩
/-- The initial registers select the search mode and start the countdown.
No assumptions on the initial contents of either memory bank are needed. -/
def initial (pos : Bool) (w : Work n) : Config n m :=
  (.reset pos (Fin.last n), {w with top := none})

/-- The operational statement concerns the very same iteration that
computes the output bits. Its budget includes clearing the output. -/
def Refines (a : Input n m) (pos : Bool) (r : Scan.Result (Fin n)) : Prop :=
  ∀ w : Work n, ∃ t ≤ 2*n + 5 + 8*(r.setup + r.scans), ∃ out : Work n,
    (step a)^[t] (initial pos w) = (.halt, out) ∧
    ∀ v, out.mark v = true ↔ v ∈ r.seen

private theorem setup_steps (a : Input n m) (pos : Bool) (w : Work n) :
    ∃ w', Matches w' ⟨∅,[]⟩ ∧
      Within a (initial pos w) (if pos then PC.seed a.seed else PC.scan .stack a.seed,w')
        (2*n+2) := by
  obtain ⟨w₀,h₀,r₀⟩ := clear_steps (a := a) pos {w with top := none} (Fin.last n)
    (fun v hv => False.elim ((Nat.not_le_of_gt v.isLt) hv)) rfl
  refine ⟨w₀,h₀,r₀.trans (j := 1) ?_⟩
  apply Within.tick
  cases pos <;> exact Within.refl _ _

theorem Represents.run (ha : Represents a A X S) :
    Refines a false (Scan.run A X S) := by
  intro w
  obtain ⟨w₀,h₀,r₀⟩ := setup_steps a false w
  obtain ⟨w₁,h₁,r₁⟩ := scan_steps ha ha.seed h₀ (by simp [Scan.Valid]) .stack
  obtain ⟨hi,hd,hc⟩ := Scan.initial A X S
  obtain ⟨w₂,h₂,r₂⟩ := visit_steps ha h₁ hi n (by rw [hd]; simp)
  obtain ⟨t,ht,he⟩ := (r₀.trans r₁).trans r₂
  refine ⟨t,?_,w₂,he,?_⟩
  · simp only [Scan.run,Fintype.card_fin,hc]
    omega
  simpa only [Scan.run,Fintype.card_fin] using h₂

theorem Represents.positive (ha : Represents a A X S) :
    Refines a true (Scan.positive A X S) := by
  intro w
  obtain ⟨w₀,h₀,r₀⟩ := setup_steps a true w
  obtain ⟨w₁,h₁,r₁⟩ := seed_steps ha ha.seed h₀ (by simp [Scan.Valid])
  obtain ⟨hi,hd,_⟩ := Scan.initial A X (Scan.first A X S)
  rw [← Scan.pushFirst_spec] at hi hd
  obtain ⟨w₂,h₂,r₂⟩ := visit_steps ha h₁ hi n (by rw [hd]; simp)
  obtain ⟨t,ht,he⟩ := (r₀.trans r₁).trans r₂
  refine ⟨t,?_,w₂,he,?_⟩
  · simp only [Scan.positive,Fintype.card_fin]
    omega
  simpa only [Scan.positive,Fintype.card_fin] using h₂

/-! ## Packing arbitrary inputs in a linear number of cells

For the existence proof only, take a bijection from pairs (row, offset)
to cell addresses. The machine sees just a head pointer per row and two
words per input cell. No enumeration is used by its transition function.
-/

private def table (A : Fin n → List (Fin n)) (S : List (Fin n)) : Ptr n → List (Fin n)
  | none => S
  | some v => A v

private abbrev Slot (r : Ptr n → List (Fin n)) := Σ i, Fin (r i).length

private theorem slots (A : Fin n → List (Fin n)) (S : List (Fin n)) :
    Fintype.card (Slot (table A S)) = S.length + Scan.entries A := by
  rw [Fintype.card_sigma, Fintype.sum_option]
  apply congrArg₂ Nat.add
  · exact Fintype.card_fin S.length
  apply sum_congr rfl
  intro i _
  exact Fintype.card_fin (A i).length

private def address (r : Ptr n → List (Fin n)) (e : Slot r ≃ Fin m)
    (i : Ptr n) (j : ℕ) : Ptr m :=
  if h : j < (r i).length then some (e ⟨i,⟨j,h⟩⟩) else none

private def layout (r : Ptr n → List (Fin n)) (e : Slot r ≃ Fin m) (X : Finset (Fin n)) :
    Input n m where
  seed := address r e none 0
  row v := address r e (some v) 0
  next p := address r e (e.symm p).1 ((e.symm p).2.val+1)
  dest p := (r (e.symm p).1).get (e.symm p).2
  gone v := decide (v ∈ X)

private theorem layout_chain (r : Ptr n → List (Fin n)) (e : Slot r ≃ Fin m)
    (X : Finset (Fin n)) (i : Ptr n) (j : ℕ) :
    Chain (layout r e X) (address r e i j) ((r i).drop j) := by
  by_cases h : j < (r i).length
  · let k : Slot r := ⟨i, ⟨j,h⟩⟩
    have hd : (layout r e X).dest (e k) = (r i)[j] := by
      exact congrArg (fun z : Slot r => (r z.1).get z.2) (e.symm_apply_apply k)
    have hn : (layout r e X).next (e k) = address r e i (j+1) := by
      exact congrArg (fun z : Slot r => address r e z.1 (z.2.val+1)) (e.symm_apply_apply k)
    rw [show address r e i j = some (e k) from dif_pos h, List.drop_eq_getElem_cons h, ← hd]
    apply Chain.cons
    rw [hn]
    exact layout_chain r e X i (j+1)
  rw [address, dif_neg h, List.drop_eq_nil_of_le (le_of_not_gt h)]
  exact .nil
termination_by (r i).length - j

/-- One cell per seed and per list entry suffices for simultaneous
representation of both search modes, including loops and repeated entries. -/
theorem exists_input (A : Fin n → List (Fin n)) (X : Finset (Fin n)) (S : List (Fin n)) :
    ∃ a : Input n (S.length + Scan.entries A), Represents a A X S := by
  let e := Fintype.equivFinOfCardEq (slots A S)
  refine ⟨layout (table A S) e X,?_,?_,?_⟩
  · simpa only [List.drop_zero, table, layout] using layout_chain (table A S) e X none 0
  · intro v
    simpa only [List.drop_zero, table, layout] using layout_chain (table A S) e X (some v) 0
  intro v
  simp [layout]

/-- The deadline is external to the machine. An earlier halt leaves the
registers and memory unchanged during any remaining steps. -/
def CorrectAt (a : Input n m) (pos : Bool) (deadline : ℕ) (T : Finset (Fin n)) : Prop :=
  ∀ w : Work n,
    let c := (step a)^[deadline] (initial pos w)
    c.1 = .halt ∧ ∀ v, c.2.mark v = true ↔ v ∈ T

theorem Refines.correctAt {r : Scan.Result (Fin n)} {pos : Bool} {b : ℕ}
    (h : Refines a pos r) (hb : 2*n + 5 + 8*(r.setup + r.scans) ≤ b) :
    CorrectAt a pos b r.seen := by
  intro w
  obtain ⟨t,ht,out,e,hm⟩ := h w
  have hfix (j : ℕ) : (step a)^[j] (.halt,out) = (.halt,out) := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  have he : (step a)^[b] (initial pos w) = (.halt,out) := by
    rw [← Nat.sub_add_cancel (ht.trans hb),iterate_add_apply,e,hfix]
  dsimp only
  rw [he]
  exact ⟨rfl,hm⟩

/-- All seeds may repeat in ordinary mode. The deadline counts every seed,
and one pop and row scan per reached vertex. -/
theorem Represents.run_linear (h : Represents a A X S) :
    CorrectAt a false (10*n + 8*(S.length + Scan.entries A) + 5)
      (Scan.run A X S).seen := by
  apply h.run.correctAt
  have hc := Scan.run_scans A X S
  rw [Fintype.card_fin] at hc
  rw [(Scan.run_spec A X S).2]
  omega

/-- Positive mode reads one row per surviving seed. With distinct seeds
the rows can be inspected at most twice, once per phase. -/
theorem Represents.positive_linear (h : Represents a A X S) (hs : S.Nodup) :
    CorrectAt a true (18*n + 16*Scan.entries A + 5) (Scan.positive A X S).seen := by
  apply h.positive.correctAt
  obtain ⟨hc,hd⟩ := Scan.positive_cost A X hs
  rw [Fintype.card_fin] at hc hd
  omega

end DFVS.RamReach
