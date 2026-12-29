import Control

/-!
# Starting the recursive Word-RAM controller from a dense graph header

The twelve-instruction prefix constructs exactly the initial register bank
of Flat.Control. All subsequent branch targets are relocated. The graph
and mask operations at the two ports still have indexed semantics.
-/

namespace DFVS.Flat.InitControl

open Cslib.WordRAM Indexed.RecControl

def setup : Program .standard 12 := [
  .op (.const 1 1), .op (.load 4 1), .branch (.lt 0 4) 4, .op (.const 5 1),
  .op (.const 2 2), .op (.load 2 2), .op (.bin .add 4 4 2),
  .op (.const 3 3), .op (.load 3 3), .op (.bin .add 4 4 3),
  .op (.bin .add 4 4 1), .op (.copy 2 0)]

def move : Instr .standard 12 → Instr .standard 12
  | .jump i => .jump (12+i)
  | .branch c i => .branch c (12+i)
  | i => i

def program := setup ++ Control.program.map move

theorem length : program.length = 59 := rfl

def shift (s : State 12) : State 12 := ⟨12+s.pc,s.data⟩

def liftOutcome : Outcome 12 → Outcome 12
  | .next s => .next (shift s)
  | .halt v => .halt v
  | .fault => .fault

theorem fetch (i : ℕ) : program[12+i]? = Control.program[i]?.map move := by
  rw [program,List.getElem?_append_right (show setup.length ≤ 12+i from Nat.le_add_right 12 i),
    show setup.length = 12 by rfl,Nat.add_sub_cancel_left,List.getElem?_map]

theorem relocated_step (w : ℕ) (s : State 12) :
    step w program (shift s) = liftOutcome (step w Control.program s) := by
  simp only [step,shift,fetch]
  cases Control.program[s.pc]? with
  | none => rfl
  | some o =>
    cases o with
    | jump | halt | rand => rfl
    | op u => cases hv : u.eval w s.data <;> simp [move,hv,liftOutcome,shift,Nat.add_assoc]
    | branch c i => by_cases h : c.Holds s.data <;> simp [move,h,liftOutcome,shift,Nat.add_assoc]

variable {w i j n m k b p : ℕ} {s t : State 12}

theorem relocate (h : Runs w Control.program s t n) :
    Runs w program (shift s) (shift t) n := by
  induction h with
  | refl => exact .refl _
  | tail a b c n hbc ih =>
    refine .tail _ _ _ _ ih ?_
    unfold Next at hbc ⊢
    rw [relocated_step,hbc]
    rfl

/-- At the two ports the indexed operation updates the specified registers
without consuming a Word-RAM instruction. All other moves are instruction
runs in the same 59-instruction program. -/
inductive Path (w : ℕ) : State 12 → State 12 → ℕ → ℕ → Prop where
  | run {s t : State 12} {n : ℕ} (h : Runs w program s t n) : Path w s t n 0
  | split {V : Type} (t : Indexed.RecControl.Task V) (x : Control.Bank)
      (hf : t.fuel ≠ 0) (he : t.d.vs.isEmpty ≠ true) :
      Path w ⟨14,x.data⟩ ⟨14,(Control.prepare x t).data⟩ 0 t.prep
  | join {V : Type} (p : Parent V) (a : Answer p.L) (b : Answer p.R) (x : Control.Bank) :
      Path w ⟨57,x.data⟩ ⟨57,(Control.answer x p a b).data⟩ 0 (p.join a b).time
  | trans {s t u : State 12} {n m c d : ℕ} (h : Path w s t n c) (g : Path w t u m d) :
      Path w s u (n+m) (c+d)

variable {R : Type} {z z' : Machine R} {x y : Control.Bank}

def point (z : Machine R) (x : Control.Bank) : State 12 := shift ⟨Control.pc z,x.data⟩

theorem segment (h : Control.Segment w z x y n) :
    Path w (point z x) (point (tick z) y) n (primitive z) := by
  cases h with
  | @leaf V t s x y n skip run =>
    rcases skip with hf|he
    · simpa [primitive,Indexed.RecControl.Task.prep,point,tick,Control.pc,branch,hf]
        using Path.run (relocate run)
    · by_cases hf : t.fuel = 0 <;>
        simpa [primitive,Indexed.RecControl.Task.prep,point,tick,Control.pc,branch,he,hf]
          using Path.run (relocate run)
  | @split V t s x y n j gate before _ after target =>
    subst j
    have h := (Path.run (relocate before)).trans (Path.split t x gate.1 gate.2)
    have g := h.trans (Path.run (relocate after))
    simpa only [Nat.zero_add,Nat.add_zero,primitive,point,Control.pc] using g
  | right go _ _ => exact .run (relocate go)
  | @join V p a s b x y go _ _ _ after =>
    have h := (Path.run (relocate go)).trans (Path.join p a b y)
    have g := h.trans (Path.run (relocate after))
    rw [Nat.zero_add,Nat.add_zero] at g
    exact g
  | finish go => exact .run (relocate go)
  | idle => exact .run (.refl _)

theorem journey {L : List Tag} {e : ℕ} (h : Control.Journey w z x L n e z' y) :
    Path w (point z x) (point z' y) n e := by
  induction h with
  | nil => exact .run (.refl _)
  | cons _ go _ _ ih => exact (segment go).trans ih


/-- Reserve the first six cells per possible pending task. This includes
the length word and header, which are dead after initialization. -/
def fuel (n m k : ℕ) := n + m + min k n + 1
def startArcs (n m k : ℕ) := 6 * fuel n m k
def width (n m : ℕ) := (n+m+1).log2 + 5

def endpoints : List (Fin n × Fin n) → List ℕ
  | [] => []
  | (a,b)::es => a.val :: b.val :: endpoints es

def input (es : List (Fin n × Fin n)) (k : ℕ) : List ℕ :=
  n :: es.length :: min k n ::
    (List.replicate (startArcs n es.length k - 4) 0 ++ endpoints es)

theorem endpoints_length (es : List (Fin n × Fin n)) :
    (endpoints es).length = 2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [endpoints,ih,Nat.mul_add]

theorem input_length (es : List (Fin n × Fin n)) (k : ℕ) :
    (input es k).length = startArcs n es.length k + 2*es.length - 1 := by
  simp only [input,List.length_cons,List.length_append,List.length_replicate,endpoints_length]
  unfold startArcs fuel
  omega

theorem fits (n m : ℕ) : Fits (width n m) (16*(n+m+1)) := by
  have h : n+m+1 < 2^((n+m+1).log2+1) :=
    (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  unfold Fits width
  rw [show (n+m+1).log2 + 5 = (n+m+1).log2+1+4 by omega,pow_add]
  omega

theorem fits_control (n m k : ℕ) :
    Fits (width n m) (6*fuel n m k+min k n+1) := by
  apply (fits n m).of_le
  unfold fuel
  omega

theorem input_fits (es : List (Fin n × Fin n)) (k : ℕ) :
    InputFits (width n es.length) (input es k) := by
  have h := fits n es.length
  constructor
  · rw [input_length]
    apply h.of_le
    unfold startArcs fuel
    omega
  intro v hv
  simp only [input,List.mem_cons,List.mem_append,List.mem_replicate] at hv
  rcases hv with rfl|rfl|rfl|⟨_,rfl⟩|hv
  · exact h.of_le (by omega)
  · exact h.of_le (by omega)
  · exact h.of_le (by omega)
  · exact fits_zero _
  have small : ∀ l : List (Fin n × Fin n), v ∈ endpoints l → v < n := by
    intro l
    induction l with
    | nil => simp [endpoints]
    | cons e l ih =>
      simp only [endpoints,List.mem_cons]
      rintro (rfl|rfl|ha)
      · exact e.1.isLt
      · exact e.2.isLt
      · exact ih ha
  have := small _ hv
  exact h.of_le (by omega)

def memory (es : List (Fin n × Fin n)) (k : ℕ) :=
  (Data.init (r := 12) (input es k)).mem

theorem endpoint_at (es : List (Fin n × Fin n)) (k i : ℕ) :
    memory es k (startArcs n es.length k + i) = (endpoints es).getD i 0 := by
  let off := startArcs n es.length k
  have ho : 4 ≤ off := by unfold off startArcs fuel; omega
  let l := [n,es.length,min k n] ++ List.replicate (off-4) 0
  have hl : l.length+1 = off := by simp [l]; omega
  have he : input es k = l ++ endpoints es := by simp [l,off,input]
  change (Data.init (r := 12) (input es k)).mem (off+i) = _
  rw [show off+i = l.length+i+1 by omega,Data.init_mem_succ,he,
    List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]


/-- The empty instance takes one more instruction to set its empty bit. -/
def count (n : ℕ) := if n = 0 then 12 else 11

def regs (M : ℕ → ℕ) (s k f e : ℕ) : Control.Bank :=
  ⟨M,s,k,f,e,0,0,0,0,0,0⟩

private theorem assign {d : Data 12} (r : Fin 12) (v : ℕ)
    (h : program[i]? = some (.op (.const r v))) (fit : Fits w v)
    (g : Runs w program ⟨i+1,d.set r v⟩ t n) :
    Runs w program ⟨i,d⟩ t (n+1) :=
  g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h (Data.put_of_fits fit))

private theorem get {d : Data 12} (r s : Fin 12) (v : ℕ)
    (h : program[i]? = some (.op (.load r s))) (hv : d.mem (d.regs s) = v)
    (g : Runs w program ⟨i+1,d.set r v⟩ t n) :
    Runs w program ⟨i,d⟩ t (n+1) := by
  subst v
  exact g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h rfl)

private theorem add {d : Data 12} (r : Fin 12) (v : ℕ)
    (h : program[i]? = some (.op (.bin .add 4 4 r)))
    (hv : d.regs 4 + d.regs r = v) (fit : Fits w v)
    (g : Runs w program ⟨i+1,d.set 4 v⟩ t n) :
    Runs w program ⟨i,d⟩ t (n+1) := by
  subst v
  exact g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h (Data.put_of_fits fit))

private theorem last {d e : Data 12} (h : ∀ u, d.regs u = e.regs u) (hm : d.mem = e.mem) :
    Runs w program ⟨i,d⟩ ⟨i,e⟩ 0 := by
  rw [Data.ext (funext h) hm]
  exact .refl _

private theorem finish {M : ℕ → ℕ} (fit : Fits w (16*(n+m+1)))
    (hb : b ≤ n) (hm : M 2 = m) (hk : M 3 = b) (e : ℕ) :
    Runs w program ⟨4,(regs M 0 0 n e).data⟩
      ⟨12,(regs M 0 b (n+m+b+1) e).data⟩ 8 := by
  refine assign 2 2 rfl (fit.of_le (by omega)) ?_
  refine get 2 2 m rfl hm ?_
  refine add 2 (n+m) rfl rfl (fit.of_le (by omega)) ?_
  refine assign 3 3 rfl (fit.of_le (by omega)) ?_
  refine get 3 3 b rfl hk ?_
  refine add 3 (n+m+b) rfl rfl (fit.of_le (by omega)) ?_
  refine add 1 (n+m+b+1) rfl rfl (fit.of_le (by omega)) ?_
  refine Relation.RelatesInSteps.head _ _ _ _ (step_op (s := ⟨11,_⟩)
    (p := program) (o := .copy 2 0) rfl rfl) ?_
  refine last ?_ rfl
  intro u
  fin_cases u <;> rfl

private theorem select {d : Data 12} (h : program[2]? = some (.branch (.lt 0 4) 4))
    (g : Runs w program ⟨if (Cond.lt 0 4).Holds d then 4 else 3,d⟩ t n) :
    Runs w program ⟨2,d⟩ t (n+1) :=
  g.head _ _ _ _ (step_branch (s := ⟨2,d⟩) h)

private theorem setup_runs (xs : List ℕ) (fit : Fits w (16*(n+m+1))) (hb : b ≤ n) :
    let M := (Data.init (r := 12) (n :: m :: b :: xs)).mem
    Runs w program (State.init (n :: m :: b :: xs))
      ⟨12,(regs M 0 b (n+m+b+1) (decide (n = 0)).toNat).data⟩ (count n) := by
  intro M
  let d := Data.init (r := 12) (n :: m :: b :: xs)
  let d' := (d.set 1 1).set 4 n
  have h : (Cond.lt 0 4).Holds d' ↔ 0 < n := Iff.rfl
  by_cases hn : n = 0
  · rw [count,if_pos hn]
    have eq : d'.set 5 1 = (regs M 0 0 n (decide (n = 0)).toNat).data := by
      rw [decide_eq_true hn]
      apply Data.ext
      · funext u; fin_cases u <;> rfl
      · rfl
    refine assign 1 1 rfl (fit.of_le (by omega)) ?_
    refine get 4 1 n rfl rfl ?_
    refine select (d := d') rfl ?_
    rw [if_neg (mt h.mp (by omega))]
    refine assign 5 1 rfl (fit.of_le (by omega)) ?_
    rw [eq]
    exact finish fit hb (M := M) rfl rfl _
  · rw [count,if_neg hn]
    have eq : d' = (regs M 0 0 n (decide (n = 0)).toNat).data := by
      rw [decide_eq_false hn]
      apply Data.ext
      · funext u; fin_cases u <;> rfl
      · rfl
    refine assign 1 1 rfl (fit.of_le (by omega)) ?_
    refine get 4 1 n rfl rfl ?_
    refine select (d := d') rfl ?_
    rw [if_pos (h.mpr (by omega)),eq]
    exact finish fit hb (M := M) rfl rfl _


/-- The vertex order is fixed by the representation. Each arc of this
indexed input occurs once. The endpoints themselves are zero based. -/
def graph (es : List (Fin n × Fin n)) : Indexed.Data (Fin n) := ⟨List.finRange n,es⟩

theorem valid {es : List (Fin n × Fin n)} (he : es.Nodup) : (graph es).Valid :=
  ⟨⟨List.nodup_finRange _,List.mem_finRange⟩,he⟩

variable {es : List (Fin n × Fin n)}

def task (he : es.Nodup) (k : ℕ) := root (graph es) (valid he) (min k n)

theorem task_fuel (he : es.Nodup) (k : ℕ) : (task he k).fuel = fuel n es.length k := by
  rw [task,root_fuel]
  simp [graph,fuel]

theorem task_test (he : es.Nodup) (k : ℕ) :
    Control.test (task he k) = (decide (n = 0)).toNat := by
  change (List.finRange n).isEmpty.toNat = _
  have h : (List.finRange n).isEmpty = decide (n = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.isEmpty_iff,← List.length_eq_zero_iff,List.length_finRange,decide_eq_true_eq]
  rw [h]

def bank (he : es.Nodup) (k : ℕ) := Control.initial (task he k) (memory es k)

theorem boot (he : es.Nodup) (k : ℕ) :
    Runs (width n es.length) program (State.init (input es k)) ⟨12,(bank he k).data⟩ (count n) := by
  have eq : bank he k =
      regs (memory es k) 0 (min k n) (fuel n es.length k) (decide (n = 0)).toNat := by
    unfold bank Control.initial
    rw [task_fuel,task_test]
    rfl
  rw [eq]
  exact setup_runs _ (fits n es.length) (min_le_right k n)

theorem control_fits (he : es.Nodup) (k : ℕ) :
    Fits (width n es.length) (6*(task he k).fuel + (task he k).k + 1) := by
  rw [task_fuel]
  exact fits_control n es.length k

theorem bank_rep (he : es.Nodup) (k : ℕ) :
    Control.Rep (width n es.length) (bank he k) (start (task he k)) :=
  Control.initial_rep _ _ (control_fits he k) (Data.Bounded.init (r := 12) (input_fits es k)).2

/-- No external operation occurs before the first split request. -/
theorem first_port (he : es.Nodup) (k : ℕ) (hn : n ≠ 0) :
    Runs (width n es.length) program (State.init (input es k)) ⟨14,(bank he k).data⟩ 13 := by
  have h := boot he k
  rw [count,if_neg hn] at h
  have hf : (task he k).fuel ≠ 0 := by rw [task_fuel,fuel]; omega
  have hg : (task he k).d.vs.isEmpty ≠ true := by
    intro eq
    have := task_test he k
    simp [Control.test,eq,hn] at this
  obtain ⟨_,s,_⟩ := Control.advance (control_fits he k) (safe (task he k) 0) (bank_rep he k)
  change Control.Segment _ (Machine.enter (task he k) .base) _ _ _ at s
  generalize Control.cycles _ = c at s
  cases s with
  | leaf skip _ => exact (skip.elim hf hg).elim
  | split _ before _ _ _ => exact h.trans (relocate before)

theorem endpoints_pair (es : List (Fin n × Fin n)) (i : ℕ) (h : i < es.length) :
    (endpoints es).getD (2*i) 0 = es[i].1.val ∧
    (endpoints es).getD (2*i+1) 0 = es[i].2.val := by
  induction es generalizing i with
  | nil => simp at h
  | cons e l ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      rw [show 2*(i+1) = 2*i+2 by omega]
      exact ih i (Nat.lt_of_succ_lt_succ h)

/-- Explicit endpoint pairs can still be read above the space reserved
for the return stack. -/
def Pairs (es : List (Fin n × Fin n)) (k : ℕ) (M : ℕ → ℕ) : Prop :=
  ∀ i (hi : i < es.length),
    M (startArcs n es.length k + 2*i) = es[i].1.val ∧
    M (startArcs n es.length k + (2*i+1)) = es[i].2.val

theorem pairs (es : List (Fin n × Fin n)) (k : ℕ) : Pairs es k (memory es k) := by
  intro i hi
  rw [endpoint_at,endpoint_at]
  exact endpoints_pair es i hi

theorem preserved (he : es.Nodup) (k : ℕ) {L : List Tag} {z : Machine (Fin n)} {c e : ℕ}
    (h : Control.Journey w (start (task he k)) (bank he k) L c e z y) (i : ℕ) (hi : i ≤ L.length) :
    ∃ d, Control.Rep w d (tick^[i] (start (task he k))) ∧
      d.sp ≤ startArcs n es.length k ∧ Pairs es k d.mem := by
  obtain ⟨d,rep,lim,scratch⟩ := h.boundary (safe (task he k) 0) i hi
  rw [task_fuel] at lim scratch
  refine ⟨d,rep,lim,?_⟩
  intro j hj
  unfold startArcs
  rw [scratch _ (Nat.le_add_right _ _),scratch _ (Nat.le_add_right _ _)]
  exact pairs es k j hj


/-- The prefix replaces the two indexed size computations. Include the
final halt and count the indexed work at the two ports, exactly once. -/
def cost (he : es.Nodup) (k : ℕ) :=
  count n + Control.instructions (task he k) + Control.external (task he k)

theorem cost_le (he : es.Nodup) (k : ℕ) :
    cost he k ≤ 18*work (graph es) (valid he) (min k n) := by
  have h := Control.overhead (task he k)
  have hc : count n ≤ 12 := by unfold count; split <;> decide
  unfold cost
  rw [work,prelude_eq]
  simp only [task,exact_count] at h ⊢
  omega

/-- A single program from State.init up to the halt, with the exact
indexed trace recording the graph and mask operations at the ports. -/
theorem run (he : es.Nodup) (k : ℕ) :
    let t := task he k
    let w := width n es.length
    ∃ y, Control.Journey w (start t) (bank he k) (events t)
        (Control.instructions t-1) (Control.external t) (.done t.search.val) y ∧
      Path w (State.init (input es k)) ⟨58,y.data⟩
        (count n + (Control.instructions t-1)) (Control.external t) ∧
      step w program ⟨58,y.data⟩ = .halt (Control.flag t.search.val) := by
  obtain ⟨y,h,_,_,halt⟩ := Control.controller (task he k) (memory es k) (control_fits he k)
    (Data.Bounded.init (r := 12) (input_fits es k)).2
  have path := (Path.run (boot he k)).trans (journey h)
  rw [Nat.zero_add] at path
  refine ⟨y,h,path,?_⟩
  have hl := relocated_step (width n es.length) ⟨46,y.data⟩
  rw [halt] at hl
  exact hl

theorem spec (he : es.Nodup) (k : ℕ) :
    let t := task he k
    let b := min k n
    Compression.Minimum (graph es).rel k ⟨t.search.val.map Indexed.read,cost he k⟩ ∧
    cost he k ≤ 18*(2^(b*logStar b+263*(b+1))*(n+es.length+1)) := by
  obtain ⟨hmin,ht,_⟩ := solve_spec (graph es) (valid he) (min k n)
  have hv : (solve (graph es) (valid he) (min k n)).1 = (task he k).search.val := by
    rw [solve,drive_eq]
    rfl
  rw [hv] at hmin
  obtain ⟨⟨yes,no⟩,best⟩ := hmin
  refine ⟨⟨⟨?_,?_⟩,best⟩,?_⟩
  · intro X he
    have h := yes X he
    exact ⟨h.1.trans (min_le_left _ _),h.2⟩
  · intro he X hX
    exact no he X (le_min hX (by simpa using Finset.card_le_univ X))
  · have h := (cost_le he k).trans (Nat.mul_le_mul_left _ ht)
    simpa only [Indexed.Data.vol,graph,List.length_finRange] using h


/-- With zero vertices there is no external operation at all. -/
theorem empty_graph {es : List (Fin 0 × Fin 0)} (he : es.Nodup) (k : ℕ) :
    Executes (width 0 es.length) program (State.init (input es k)) 1 18 := by
  let d := (bank he k).data
  let w := width 0 es.length
  have hf : ¬ (Cond.eq 4 0).Holds d := by
    change (task he k).fuel ≠ 0
    rw [task_fuel,fuel]
    omega
  have hz : (Cond.lt 0 5).Holds d := by
    change 0 < Control.test (task he k)
    rw [task_test]
    decide
  have h₁ : Next w program ⟨12,d⟩ ⟨13,d⟩ := by
    unfold Next
    rw [step_branch (c := .eq 4 0) (t := 33) (by rfl), if_neg hf]
  have h₂ : Next w program ⟨13,d⟩ ⟨35,d⟩ := by
    unfold Next
    rw [step_branch (c := .lt 0 5) (t := 35) (by rfl), if_pos hz]
  let z := d.set 6 1
  have h₃ : Next w program ⟨35,d⟩ ⟨36,z⟩ :=
    step_op (s := ⟨35,d⟩) (o := .copy 6 1) rfl rfl
  have h₄ : Next w program ⟨36,z⟩ ⟨37,z⟩ :=
    step_jump (s := ⟨36,z⟩) rfl
  have h₅ : Next w program ⟨37,z⟩ ⟨58,z⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 0) (t := 58) (by rfl), if_pos (by rfl)]
  have h₆ : step w program ⟨58,z⟩ = .halt 1 :=
    step_halt (s := ⟨58,z⟩) (i := 6) rfl
  have first := boot he k
  have last : Runs w program ⟨12,d⟩ ⟨58,z⟩ 5 :=
    .tail _ _ _ _ (.tail _ _ _ _ (.tail _ _ _ _ (.tail _ _ _ _ (.single h₁) h₂) h₃) h₄) h₅
  exact ⟨_,_,first.trans last,h₆,rfl⟩

end DFVS.Flat.InitControl
