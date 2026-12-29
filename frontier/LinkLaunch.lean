import LinkScale

/-!
# Preparing the root controller in the physical register file

The graph and the disjoint-query workspace can occupy the first two
worker address ranges. The scalar controller uses the third. Its local
memory is the actual restriction of physical memory, with no setup
condition on the contents beyond their word bound.
-/
namespace DFVS.Flat.LinkLaunch
open Cslib.WordRAM
open Link (Layout Arg Segment)
open Slots (width)
open InitControl (graph task)
open LinkInput (Ready Header)

variable {n k w q : ℕ} {es xs : List (Fin n × Fin n)} {y z : Data 48}

def base (w : ℕ) := 2*2^w

theorem room (w : ℕ) : base w + 2^w ≤ 2^(w+2) := by
  unfold base; rw [pow_add]; omega

theorem lower (w : ℕ) : 2^(w+1) = base w := by rw [base,pow_succ,Nat.mul_comm]

theorem capacity (hq : 0 < q) : 2^(width q + 2) ≤ 1024*(q*q) := by
  have := Slots.capacity hq
  rw [pow_add]
  omega

def layout : Layout 12 48 := Layout.low (by decide)

def args : List (Arg 48) := [
  .const 25 2, .bin .shiftLeft 25 25 24,
  .const 0 0, .const 1 1, .const 2 0, .copy 3 18,
  .bin .add 4 16 15, .bin .add 4 4 3, .bin .add 4 4 1,
  .bin .sub 5 1 16, .const 6 0, .const 7 0, .const 8 0, .const 9 0,
  .const 10 0, .const 11 0, .copy 12 25]

def launch := LinkScale.prepare.seq (Segment.assignments args)

theorem size : launch.size = 258 := rfl

theorem good : launch.Good := LinkScale.good.seq (Segment.assignments_good _)

def time (n m l : ℕ) := LinkScale.time n m l + 17

def initial (w : ℕ) (hx : xs.Nodup) (k : ℕ) (y : Data 48) :=
  Control.initial (task hx k) (fun i => y.mem (base w+i))

def Implements (w : ℕ) (hx : xs.Nodup) (k : ℕ) (y : Data 48) :=
  Link.View layout w (base w) (initial w hx k y).data y

structure Started (es : List (Fin n × Fin n)) (k : ℕ)
    (xs : List (Fin n × Fin n)) (y : Data 48) : Prop where
  nodup : xs.Nodup
  eq : ∀ e, e ∈ xs ↔ e ∈ es
  length : xs.length ≤ es.length
  header : Header y n es.length k xs.length
  endpos : y.regs 22 = 8*(n+es.length+1)+2*n+2*xs.length
  arcpos : y.regs 23 = 8*(n+es.length+1)+2*n
  exponent : y.regs 24 = width (n+es.length+1)
  offset : y.regs 25 = base (width (n+es.length+1))
  graph : Slots.GraphAt y.mem Fin.val (graph xs) (8*(n+es.length+1))
  words : Slots.Words (width (n+es.length+1)) y.mem
  bound : y.Bounded (width (n+es.length+1)+2)
  control : Implements (width (n+es.length+1)) nodup k y

theorem Started.rep (h : Started es k xs y) :
    Control.Rep (width (n+es.length+1)) (initial (width (n+es.length+1)) h.nodup k y)
      (Indexed.RecControl.start (task h.nodup k)) := by
  apply Control.initial_rep
  · rw [InitControl.task_fuel]
    change Fits _ (6*InitControl.fuel n xs.length k + min k n + 1)
    have := h.length
    unfold InitControl.fuel
    exact (Dedup.room n es.length).of_le (by omega)
  exact fun i => h.words _

set_option maxHeartbeats 900000 in
theorem setup (h : Ready es k xs y) (hw : y.regs 24 = width (n+es.length+1)) :
    (Segment.assignments args).RunsTo (width (n+es.length+1)+2) y (Arg.eval y args) 17 ∧
      Started es k xs (Arg.eval y args) := by
  let w := width (n+es.length+1)
  have hi := (Dedup.room n es.length).mono (Nat.le_add_right _ 2)
  have hb : Fits (w+2) (2*2^w) := Link.address (room w) (fits_zero w)
  have len := h.length
  have ok : Arg.Safe (w+2) y args := by
    simp [Arg.Safe,Arg.safe,Arg.value,args,Arg.assign,Arg.dest,Function.update,
      h.header.vertices,h.header.distinct,h.header.budget,hw,Nat.shiftLeft_eq]
    all_goals repeat' first | apply And.intro | exact hi.of_le (by omega) | exact hb
  have steps := Segment.assign ok
  have run := steps (Link.At.whole ((Segment.assignments args).code 0))
  have bw : y.Bounded (w+2) := ⟨fun i => (h.bounded.1 i).mono (by unfold w; omega),
    fun i => (h.bounded.2 i).mono (by unfold w; omega)⟩
  have keep (j : Fin 48) (l : 15 ≤ j.val) (e : j ≠ 25) :
      (Arg.eval y args).regs j = y.regs j := by
    apply Arg.away
    have small : ∀ a ∈ args, a.dest.val ≤ 12 ∨ a.dest = 25 := by simp [args,Arg.dest]
    intro a ha
    rcases small a ha with h'|h'
    · omega
    exact h'.symm ▸ e
  have off : (Arg.eval y args).regs 25 = base w := by
    simp [Arg.eval,args,Arg.assign,Arg.dest,Arg.value,Function.update,hw,Nat.shiftLeft_eq,base,w]
  refine ⟨steps,h.nodup,h.eq,len,h.header.frame (by decide) keep,
    (keep 22 (by decide) (by decide)).trans h.endpos,
    (keep 23 (by decide) (by decide)).trans h.arcpos,
    (keep 24 (by decide) (by decide)).trans hw,off,?_,?_,run.bounded bw,
    ⟨?_,?_,fun _ _ => rfl⟩⟩
  · rw [Arg.mem]; exact h.graph
  · rw [Arg.mem]; exact h.bounded.2
  · have he : 1-n = (decide (n=0)).toNat := by cases n <;> simp
    have hk : (task h.nodup k).k = min k n := rfl
    intro j
    fin_cases j <;>
      simp [initial,Control.initial,Control.Bank.data,InitControl.task_fuel,InitControl.fuel,
        InitControl.task_test,hk,layout,Layout.low,args,Arg.eval,Arg.assign,Arg.value,
        Arg.dest,Function.update,h.header.vertices,h.header.distinct,h.header.budget,he]
  exact off

theorem execute {Q : Program .standard 48} (hp : ¬Q.ReadsWidth)
    (code : Link.At Q 0 (launch.code 0)) (es : List (Fin n × Fin n)) (k : ℕ) :
    ∃ xs y, Runs (width (n+es.length+1)+2) Q (State.init (Dedup.input es k))
        ⟨launch.size,y⟩ (time n es.length xs.length) ∧ Started es k xs y := by
  obtain ⟨xs,y,go,h,hw⟩ := LinkScale.execute es k
  obtain ⟨steps,post⟩ := setup h hw
  obtain ⟨left,right⟩ := Segment.split (A := LinkScale.prepare) (B := Segment.assignments args) code
  have run := (Runs.mono_width hp (go left) (Nat.le_add_right _ 2)).trans (steps right)
  exact ⟨xs,_,run,post⟩

end DFVS.Flat.LinkLaunch
