import LinkDispatch
import LinkSplit

/-!
# From a raw input to the first split status by one fixed program

The open fragment can be placed before a continuation. Its two return
cases are empty-input success and fall-through to the continuation with
the split status in register 14. The closed version returns that status,
which in particular decides the full zero-budget problem.
-/
namespace DFVS.Flat.LinkFront
open Cslib.WordRAM
open Link (At Segment)
open Slots (width)
open LinkLaunch (Started)
open InitControl (graph)

variable {n k : ℕ} {es xs : List (Fin n × Fin n)} {y z : Data 48}
  {Q : Program .standard 48}

def opening := LinkDispatch.front.seq LinkSplit.beginSplit

def program := opening.close 14

theorem good : opening.Good := LinkDispatch.good.seq LinkSplit.good

theorem size : opening.size = 820 := rfl

theorem fixed : program.length = 821 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨?_,Segment.close_fixed good 14⟩
  rw [program,Segment.close,List.length_append,opening.length,size]
  rfl

theorem params (h : Started es k xs y) :
    LinkPivot.Params y (graph xs) (n+es.length+1) (min k n) := by
  refine ⟨h.header.budget,h.header.volume,h.header.diagonal,?_,?_,?_,h.exponent,h.offset⟩
  · simpa only [graph,List.length_finRange] using h.header.words
  · simpa only [graph,List.length_finRange] using h.endpos
  simpa only [graph,List.length_finRange] using h.arcpos

theorem vol (h : Started es k xs y) : (graph xs).vol ≤ n+es.length+1 := by
  have := h.length
  simp only [Indexed.Data.vol,graph,List.length_finRange]
  omega

theorem split (h : Started es k xs y) :
    let q := n+es.length+1
    ∃ z t, LinkSplit.beginSplit.RunsTo (width q) y z t ∧
      t ≤ LinkSplit.cost (graph xs) (min k n) ∧
      LinkSplit.Result y z (graph xs) Fin.val q (min k n) := by
  have hn : Keys.Names (@Fin.val n) (n+es.length+1) :=
    ⟨fun _ _ e => Fin.ext e,fun v => by omega⟩
  exact LinkSplit.execute (params h) (InitControl.valid h.nodup) hn (vol h)
    (by omega) h.words h.graph

/-- A trace starts with standard CSLib initialization. In the nonempty
case it reaches the next instruction with the result registers intact.
The memory from the beginning of the query arena onwards is preserved. -/
theorem execute (hp : ¬Q.ReadsWidth) (code : At Q 0 (opening.code 0))
    (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    let W := width q+2
    let s := State.init (r := 48) (Dedup.input es k)
    ∃ xs y, Started es k xs y ∧
      (n = 0 → Executes W Q s 1 (LinkLaunch.time n es.length xs.length+14)) ∧
      (0 < n → ∃ z t,
        Runs W Q s ⟨opening.size,z⟩ t ∧
        t+1 ≤ 366*q ∧ z.Bounded W ∧
        LinkSplit.Result y z (graph xs) Fin.val q (min k n) ∧
        ∀ i, 2^width q ≤ i → z.mem i = y.mem i) := by
  intro q W s
  obtain ⟨a,b⟩ := Segment.split (A := LinkDispatch.front) (B := LinkSplit.beginSplit) code
  obtain ⟨xs,y,h,enter,empty⟩ := LinkDispatch.execute hp a es k
  refine ⟨xs,y,h,empty,?_⟩
  intro hn
  obtain ⟨z,t,run,time,r⟩ := split h
  have go := (enter hn).trans (Runs.mono_width hp (run b) (Nat.le_add_right _ 2))
  have init := Data.Bounded.init (r := 48) (Dedup.input_fits es k)
  have hb : s.data.Bounded W :=
    ⟨fun i => (init.1 i).mono (Nat.le_add_right _ 2),fun i => (init.2 i).mono (Nat.le_add_right _ 2)⟩
  refine ⟨z,_,go,?_,Runs.bounded go hb,r,r.protected (Nat.succ_pos _)⟩
  have u := LinkDispatch.time_le (n := n) h.length
  have v := time.trans (LinkSplit.time_le (graph xs) (min k n))
  simp only [graph,List.length_finRange] at v
  have := h.length
  unfold q
  omega

def Status (es : List (Fin n × Fin n)) (k v : ℕ) :=
  (FVS (Indexed.relation n es) ∅ ∧ v = 1) ∨
  (¬FVS (Indexed.relation n es) ∅ ∧ v = if k = 0 then 0 else min k n+1)

theorem status (h : Started es k xs y)
    (r : LinkSplit.Result y z (graph xs) Fin.val (n+es.length+1) (min k n)) (hn : 0 < n) :
    Status es k (z.regs 14) := by
  have rel : (graph xs).rel = Indexed.relation n es := by
    funext u v
    exact propext (h.eq (u,v))
  have p := ((InitControl.valid h.nodup).pivot Indexed.zero).1
  rw [rel,Indexed.read_zero] at p
  rw [r.flag]
  cases e : ((graph xs).pivot Indexed.zero).val with
  | none => exact .inl ⟨p.mp e,rfl⟩
  | some v =>
    refine .inr ⟨(fun hv => by rw [e] at p; cases p.mpr hv),?_⟩
    simp only [SplitStart.status]
    split_ifs <;> omega

def deadline (q : ℕ) := 366*q

theorem closed (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    let W := width q+2
    let s := State.init (r := 48) (Dedup.input es k)
    ∃ v t, Executes W program s v t ∧ Status es k v ∧ t ≤ deadline q ∧
      run W program (deadline q) s = some (v,t) := by
  intro q W s
  have code : At program 0 (opening.code 0 ++ [.halt 14]) := At.whole _
  obtain ⟨xs,y,h,stop,ready⟩ := execute fixed.2.2 code.left es k
  by_cases hn : n = 0
  · have hv : FVS (Indexed.relation n es) ∅ := fun v => by have := v.isLt; omega
    have le : LinkLaunch.time n es.length xs.length+14 ≤ deadline q := by
      have := LinkDispatch.time_le (n := n) h.length
      unfold deadline q
      omega
    exact ⟨1,_,stop hn,.inl ⟨hv,rfl⟩,le,run_mono (stop hn).run_eq le⟩
  obtain ⟨z,t,go,le,_,r,_⟩ := ready (Nat.pos_of_ne_zero hn)
  have last := code.right.single
  rw [opening.length,Nat.zero_add] at last
  have halt : Executes W program s (z.regs 14) (t+1) :=
    Executes.of_runs go (.halt (step_halt (s := ⟨opening.size,z⟩) (i := 14) last))
  exact ⟨_,_,halt,status h r (Nat.pos_of_ne_zero hn),le,run_mono halt.run_eq le⟩

theorem zero_budget (es : List (Fin n × Fin n)) :
    let q := n+es.length+1
    ∃ v t, run (width q+2) program (deadline q) (State.init (Dedup.input es 0)) = some (v,t) ∧
      t ≤ deadline q ∧ v ≤ 1 ∧ (v = 1 ↔ FVS (Indexed.relation n es) ∅) := by
  obtain ⟨v,t,_,h,b,r⟩ := closed es 0
  refine ⟨v,t,r,b,?_⟩
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]

end DFVS.Flat.LinkFront
