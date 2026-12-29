import LinkSeparator

/-!
# From the raw Word RAM state to a complete separator plan

This is a single relocatable prefix. The optional last halt returns
the split success bit. The full three-bank plan is available before
the halt, for a recursive caller to use on a cyclic graph.
-/
namespace DFVS.Flat.LinkRawSplit
open Cslib.WordRAM
open Link (At Segment)
open LinkLaunch (Started)
open Slots (width)
open InitControl (graph)
open Indexed (zero single diff one)

variable {n k q : ℕ} {es xs : List (Fin n × Fin n)} {y z : Data 48}
  {Q : Program .standard 48}

def entry := LinkDispatch.front.seq LinkSeparator.separator
def program := entry.close 41

theorem good : entry.Good := LinkDispatch.good.seq LinkSeparator.good

theorem size : entry.size = 8161 := rfl

theorem sizes : LinkDivision.evaluate.size = 2718 ∧ LinkAdvance.loop.size = 5455 ∧
    LinkSeparator.separator.size = 7807 := ⟨rfl,rfl,rfl⟩

theorem fixed : program.length = 8162 ∧ program.IsRandFree ∧ ¬program.ReadsWidth :=
  ⟨by rw [program,Segment.close,List.length_append,entry.length,size]; rfl,
    Segment.close_fixed good _⟩

def deadline (q k : ℕ) := (280000*(k+1)^2+600)*q

theorem rounds_bound {V : Type} [Fintype V] [DecidableEq V] (d : Indexed.Data V)
    (q k : ℕ) (hv : d.vol ≤ q) :
    SplitPivot.rounds d k ≤ 1400*(k+1)^2*q+1 := by
  unfold SplitPivot.rounds
  cases (d.pivot zero).val with
  | none => exact Nat.zero_le _
  | some v =>
    by_cases h : k = 0
    · simp [h]
    simp only [if_neg h]
    have le := d.rounds_time v k (k+1) (single v) (diff one (single v))
    rw [show (k+1)*(1400*((k+1)*d.vol)) = 1400*(k+1)^2*d.vol by ring] at le
    exact le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hv) _)

theorem charge (h : Started es k xs y) :
    let q := n+es.length+1
    LinkLaunch.time n es.length xs.length+6+LinkSplit.cost (graph xs) (min k n)+
      (200*SplitPivot.rounds (graph xs) (min k n)+23)+1 ≤ deadline q (min k n) := by
  intro q
  have launch := LinkDispatch.time_le (n := n) h.length
  have split := LinkSplit.time_le (graph xs) (min k n)
  simp only [graph,List.length_finRange] at split
  change LinkSplit.cost (graph xs) (min k n) ≤ 244*n+150*xs.length+200 at split
  have it := rounds_bound (graph xs) q (min k n) (LinkFront.vol h)
  have len := h.length
  rw [show deadline q (min k n) = 200*(1400*(min k n+1)^2*q)+600*q by unfold deadline; ring]
  change LinkLaunch.time n es.length xs.length+14 ≤ 122*q at launch
  have : q = n+es.length+1 := rfl
  omega

theorem execute (hp : ¬Q.ReadsWidth) (code : At Q 0 (entry.code 0))
    (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    let W := width q+2
    let s := State.init (r := 48) (Dedup.input es k)
    ∃ xs y, Started es k xs y ∧
      (n = 0 → Executes W Q s 1 (LinkLaunch.time n es.length xs.length+14)) ∧
      (0 < n → ∃ z t, Runs W Q s ⟨entry.size,z⟩ t ∧ t+1 ≤ deadline q (min k n) ∧
        z.Bounded W ∧
        LinkSeparator.Result y z (graph xs) Fin.val q (min k n) ((graph xs).split (min k n)).val ∧
        (∀ i, 2^width q ≤ i → z.mem i = y.mem i)) := by
  intro q W s
  obtain ⟨a,b⟩ := Segment.split (A := LinkDispatch.front) (B := LinkSeparator.separator) code
  obtain ⟨xs,y,h,start,empty⟩ := LinkDispatch.execute hp a es k
  refine ⟨xs,y,h,empty,?_⟩
  intro hn
  have keys : Keys.Names (@Fin.val n) q := ⟨fun _ _ e => Fin.ext e,fun i => by unfold q; omega⟩
  obtain ⟨p,_,go,le,hs⟩ := LinkFront.split h
  obtain ⟨z,_,tail,time,out⟩ := LinkSeparator.tail_run hs (InitControl.valid h.nodup)
    keys (LinkFront.vol h) (by omega)
  have run := Runs.mono_width hp ((go.seq tail) b) (Nat.le_add_right _ 2)
  refine ⟨z,_,(start hn).trans run,?_,run.bounded h.bound,out,?_⟩
  · have lim := charge h
    unfold q
    omega
  intro i l
  exact out.high i (le_trans (NetMasks.room (q := q) (Nat.succ_pos _)).le l)

def Answer (es : List (Fin n × Fin n)) (k v : ℕ) :=
  (n = 0 ∧ v = 1) ∨ (0 < n ∧ ∃ xs : List (Fin n × Fin n),
    xs.Nodup ∧ (∀ e, e ∈ xs ↔ e ∈ es) ∧ v = ((graph xs).split (min k n)).val.isSome.toNat)

theorem closed (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    let W := width q+2
    let s := State.init (r := 48) (Dedup.input es k)
    ∃ v t, Executes W program s v t ∧ t ≤ deadline q (min k n) ∧
      run W program (deadline q (min k n)) s = some (v,t) ∧ Answer es k v := by
  intro q W s
  have code : At program 0 (entry.code 0 ++ [.halt 41]) := At.whole _
  obtain ⟨xs,y,h,stop,ready⟩ := execute fixed.2.2 code.left es k
  by_cases hn : n = 0
  · have le : LinkLaunch.time n es.length xs.length+14 ≤ deadline q (min k n) := by
      have := LinkDispatch.time_le (n := n) h.length
      unfold deadline q
      rw [Nat.add_mul]
      omega
    exact ⟨1,_,stop hn,le,run_mono (stop hn).run_eq le,.inl ⟨hn,rfl⟩⟩
  have hn' := Nat.pos_of_ne_zero hn
  obtain ⟨z,t,go,le,_,out,_⟩ := ready hn'
  have last := code.right.single
  rw [entry.length,Nat.zero_add] at last
  have halt : Executes W program s (z.regs 41) (t+1) :=
    Executes.of_runs go (.halt (step_halt (s := ⟨entry.size,z⟩) (i := 41) last))
  exact ⟨_,_,halt,le,run_mono halt.run_eq le,.inr ⟨hn',xs,h.nodup,h.eq,out.flag⟩⟩

end DFVS.Flat.LinkRawSplit
