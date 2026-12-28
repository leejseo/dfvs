import DFVS.Chain

/-!
# A two-pass SCC machine on indexed linked rows

Vertex names are word indices. Each list is addressed by its head
pointer. The only list operations in the machine are inspecting the
head, following the tail and prepending a fixed-size cell. The second
pass reads the finishing list of the first pass directly. The two
mutable banks have one bit and one label per vertex, with single-cell
writes. The same control handles both passes.

The start state uses blank banks. The optional initialization routine
below clears arbitrary banks by a scan of the supplied vertex list.
-/

namespace DFVS.RamScc
open Finset Function

variable {N : Type*}

/-- A complete vertex list and two adjacency tables. Parallel entries
are allowed. The header bounds their lengths separately. -/
structure Rows [Fintype N] (V : List N) (A B : N → List N)
    (G : N → N → Prop) (m : ℕ) : Prop where
  all : ∀ x, x ∈ V
  nodup : V.Nodup
  fwd : ∀ x y, y ∈ A x ↔ G x y
  rev : ∀ x y, y ∈ B x ↔ G y x
  fwd_len : ∑ x, (A x).length ≤ m
  rev_len : ∑ x, (B x).length ≤ m

structure Work (N : Type*) where
  mark : N → Bool
  tag : N → ℕ
  out : List N

structure Config (N : Type*) where
  work : Work N
  next : ℕ
  roots : List N
  stack : List (N × List N)

def blank (N : Type*) : Work N := ⟨fun _ => false,fun _ => 0,[]⟩

def start (V : List N) : Config N := ⟨blank N,0,V,[]⟩

def leave (s : Work N) (x : N) : Work N := {s with out := x :: s.out}

variable [DecidableEq N]

def enter (s : Work N) (k : ℕ) (x : N) : Work N :=
  ⟨update s.mark x true,update s.tag x k,s.out⟩

/-- On first discovery, mark x, assign the current tree label, read
one row pointer and push a frame. Otherwise skip the entry. -/
def test (A : N → List N) (x : N) (c : Config N) : Config N :=
  if c.work.mark x then c
  else ⟨enter c.work (c.next - 1) x,c.next,c.roots,(x,A x) :: c.stack⟩

/-- A tick consumes a root, pops a finished frame, or consumes a row
entry. A consumed root increments the label counter even when already
marked. A row entry advances the current frame's pointer in place.
After the last pop and last root, further ticks are idle. -/
def step (A : N → List N) : Config N → Config N
  | ⟨s,k,L,(x,[]) :: S⟩ => ⟨leave s x,k,L,S⟩
  | ⟨s,k,L,(x,y :: R) :: S⟩ => test A y ⟨s,k,L,(x,R) :: S⟩
  | ⟨s,k,[],[]⟩ => ⟨s,k,[],[]⟩
  | ⟨s,k,x :: L,[]⟩ => test A x ⟨s,k+1,L,[]⟩

def clock (A : N → List N) : ℕ → Config N → Config N
  | 0, c => c
  | t+1, c => clock A t (step A c)

theorem clock_eq (A : N → List N) (t : ℕ) (c : Config N) :
    clock A t c = (step A)^[t] c := by
  induction t generalizing c with
  | zero => rfl
  | succ _ ih => exact ih _

def pass (V : List N) (A : N → List N) (n m : ℕ) : Config N :=
  clock A (2*n+m) (start V)

def rank (V : List N) (A B : N → List N) (n m : ℕ) : N → ℕ :=
  let first := pass V B n m
  let second := pass first.work.out A n m
  second.work.tag

/-- A reset tick clears the two bank entries addressed by one vertex. -/
def reset (s : Work N) (x : N) : Work N :=
  ⟨update s.mark x false,update s.tag x 0,[]⟩

def initializeBanks (V : List N) (s : Work N) : Config N :=
  ⟨V.foldl reset {s with out := []},0,V,[]⟩

private theorem reset_spec (V : List N) (s : Work N) (hs : s.out = []) :
    (V.foldl reset s).out = [] ∧
    ∀ v, (V.foldl reset s).mark v = (if v ∈ V then false else s.mark v) ∧
         (V.foldl reset s).tag v = (if v ∈ V then 0 else s.tag v) := by
  induction V generalizing s with
  | nil => simp [hs]
  | cons x V ih =>
    obtain ⟨ho,h⟩ := ih (reset s x) rfl
    refine ⟨ho,fun v => ?_⟩
    rw [List.foldl_cons,(h v).1,(h v).2]
    by_cases hx : v = x
    · subst v
      simp [reset]
    simp [reset,hx]

theorem initializeBanks_eq (V : List N) (s : Work N) (h : ∀ x, x ∈ V) :
    initializeBanks V s = start V := by
  let t := V.foldl reset {s with out := []}
  obtain ⟨ho,hb⟩ := reset_spec V {s with out := []} rfl
  have he : t = blank N := by
    have hm : t.mark = fun _ => false := funext fun x => (hb x).1.trans (if_pos (h x))
    have ht : t.tag = fun _ => 0 := funext fun x => (hb x).2.trans (if_pos (h x))
    change t.out = [] at ho
    calc
      t = ⟨t.mark,t.tag,t.out⟩ := rfl
      _ = blank N := by rw [hm,ht,ho]; rfl
  exact congrArg (fun w => Config.mk w 0 V []) he

variable [Fintype N]

def Work.seen (s : Work N) : Finset N := univ.filter (fun x => s.mark x)

omit [DecidableEq N] in
@[simp] theorem mem_seen (s : Work N) (x : N) :
    x ∈ s.seen ↔ s.mark x = true := by
  simp [Work.seen]

@[simp] theorem seen_enter (s : Work N) (k : ℕ) (x : N) :
    (enter s k x).seen = insert x s.seen := by
  ext y
  by_cases he : y = x
  · simp [he,enter]
  simp [enter,he]

omit [DecidableEq N] in
@[simp] theorem seen_leave (s : Work N) (x : N) :
    (leave s x).seen = s.seen := rfl

omit [DecidableEq N] in
@[simp] theorem seen_blank : (blank N).seen = ∅ := by
  ext x
  simp [blank]

/-- All prefixes of a pass use at most n stack and output cells
combined. Zero is permitted in a bank before a vertex is marked. -/
structure Bounded (n : ℕ) (c : Config N) : Prop where
  counter : c.next + c.roots.length = n
  cells : c.stack.length + c.work.out.length = c.work.seen.card
  labels : ∀ x, c.work.tag x ≤ n

variable {n m : ℕ} {V : List N} {G : N → N → Prop}
  {A B : N → List N} {s : Work N} {c : Config N}

theorem Bounded.test (h : Bounded n c) (A : N → List N) (x : N) :
    Bounded n (test A x c) := by
  unfold RamScc.test
  split
  · exact h
  rename_i hx
  have hm : x ∉ c.work.seen := (mem_seen _ _).not.mpr hx
  refine ⟨h.counter,?_,?_⟩
  · rw [List.length_cons,seen_enter,card_insert_of_notMem hm]
    change c.stack.length + 1 + c.work.out.length = _
    have := h.cells
    omega
  · intro y
    by_cases he : y = x
    · subst y
      simp [enter]
      have := h.counter
      omega
    simpa [enter,he] using h.labels y

theorem Bounded.step (h : Bounded n c) (A : N → List N) :
    Bounded n (step A c) := by
  obtain ⟨s,k,L,S⟩ := c
  cases S with
  | nil =>
    cases L with
    | nil => exact h
    | cons x L =>
      apply Bounded.test
      refine ⟨?_,h.cells,h.labels⟩
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.counter
  | cons p S =>
    obtain ⟨x,R⟩ := p
    cases R with
    | nil =>
      refine ⟨h.counter,?_,h.labels⟩
      have he := h.cells
      simp only [RamScc.step,leave,List.length_cons] at he ⊢
      change _ = s.seen.card
      omega
    | cons y R =>
      apply Bounded.test
      exact ⟨h.counter,h.cells,h.labels⟩

theorem clock_bounds (V : List N) (A : N → List N) (d : ℕ) :
    let c := clock A d (start V)
    c.next + c.roots.length = V.length ∧
    c.stack.length + c.work.out.length ≤ Fintype.card N ∧
    ∀ x, c.work.tag x ≤ V.length := by
  have hb : Bounded V.length (clock A d (start V)) := by
    rw [clock_eq]
    induction d with
    | zero => exact ⟨by simp [start],by simp [start,blank,Work.seen],fun _ => Nat.zero_le _⟩
    | succ _ ih => rw [iterate_succ_apply']; exact ih.step _
  exact ⟨hb.counter,hb.cells.trans_le (card_le_univ _),hb.labels⟩

theorem Rows.length (h : Rows V A B G m) : V.length = Fintype.card N := by
  have he : V.toFinset = univ := eq_univ_of_forall fun x => List.mem_toFinset.mpr (h.all x)
  rw [← List.toFinset_card_of_nodup h.nodup,he,card_univ]

end DFVS.RamScc
