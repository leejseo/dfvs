import RecLift

/-! # Initializing the 345-register machine from the untouched raw input -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Segment Arg At Fixed)
open Slots (Words width)
open Induce (Mem)
open TicketPatch (joint)
variable {w q b i j u n c : ℕ} {B D : Mem}
  {x z : Data 48} {s t : State 48} {y v : Data 345}
  {Q : Program .standard 345} {worker : Segment 345}

open InitControl (task)
variable {k : ℕ} {es xs : List (Fin n × Fin n)}

def clearArgs : List (Arg 48) := [
  .const 0 0,.const 1 0,.const 2 0,.const 3 0,.const 4 0,.const 5 0,.const 6 0,.const 7 0,
  .const 8 0,.const 9 0,.const 10 0,.const 11 0,.const 12 0,.const 13 0,.const 14 0,.const 15 0,
  .const 16 0,.const 17 0,.const 18 0,.const 19 0,.const 20 0,.const 21 0,.const 22 0,.const 23 0,
  .const 24 0,.const 25 0,.const 34 0,.const 35 0,.const 36 0,.const 37 0,.const 38 0,.const 39 0,
  .const 40 0,.const 41 0,.const 42 0,.const 43 0,.const 44 0,.const 45 0,.const 46 0,.const 47 0]

def prepare := opening.seq (Segment.assignments clearArgs)

theorem prepare_good : prepare.Good :=
  (LinkLaunch.good.seq (Segment.assignments_good _)).seq (Segment.assignments_good _)

theorem prepare_size : prepare.size = 307 := rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
theorem cleared (s : Entry q (Slots.stride q) i b Fin.val (InitControl.graph xs) x)
    (hq : 0 < q) (hb : b ≤ q) (hf : i ≤ 2*q) (hv : n+xs.length+1 ≤ q) :
    let v := Arg.eval x clearArgs
    (Segment.assignments clearArgs).RunsTo (width q+2) x v 40 ∧
    Entry q (Slots.stride q) i b Fin.val (InitControl.graph xs) v ∧ Clean q 0 v := by
  intro v
  have ok : Arg.Safe (width q+2) x clearArgs := by
    simp [clearArgs,Arg.Safe,Arg.safe,Arg.value]
  refine ⟨Segment.assign ok,⟨⟨⟨s.volume,s.start,s.fuel,s.bits,s.high⟩,s.budget,s.n,s.m⟩,
    s.graph,s.words⟩,?_,s.words⟩
  have hi := Pivot.room hq
  have h26 : Fits (width q) (x.regs 26) := s.budget.symm ▸ hi.of_le (by omega)
  have h27 : Fits (width q) (x.regs 27) := by rw [s.volume]; exact hi.of_le (by omega)
  have h28 : Fits (width q) (x.regs 28) := by
    rw [s.n]; simp only [InitControl.graph,List.length_finRange]; exact hi.of_le (by omega)
  have h29 : Fits (width q) (x.regs 29) := by
    rw [s.m]; simp only [InitControl.graph]; exact hi.of_le (by omega)
  have h30 : Fits (width q) (x.regs 30) := by
    rw [s.start]; exact (Slots.room hq (Nat.zero_le _)).of_le (by simp)
  have h31 : Fits (width q) (x.regs 31) := by rw [s.fuel]; exact hi.of_le (by omega)
  have h32 : Fits (width q) (x.regs 32) := by rw [s.bits]; exact fits_self _
  intro r hr
  fin_cases r <;> first | exact fits_zero _ | exact h26 | exact h27 | exact h28 | exact h29 | exact h30 | exact h31 | exact h32 | exact False.elim ((by decide : small 0 33 ≠ true) hr)

theorem initial (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    ∃ (xs : List (Fin n × Fin n)) (hx : xs.Nodup), ∃ z u,
      let t := task hx k
      Runs (width q+2) (prepare.code 0) (State.init (Dedup.input es k)) ⟨307,z⟩ u ∧
      u ≤ 157*q ∧ xs.length ≤ es.length ∧ (∀ e, e ∈ xs ↔ e ∈ es) ∧
      Entry q (Slots.stride q) t.fuel t.k Fin.val t.d z ∧ Clean q 0 z := by
  intro q
  have loc := At.whole (prepare.code 0)
  obtain ⟨a,b⟩ := Segment.split (A := opening) (B := Segment.assignments clearArgs) loc
  obtain ⟨xs,u,_,run,le,len,eq,hx,s,_⟩ := boot_run (prepare_good 0).2 a es k
  have hq : 0 < q := Nat.succ_pos _
  have ht : (task hx k).fuel ≤ 2*q := by rw [InitControl.task_fuel]; unfold InitControl.fuel q; omega
  obtain ⟨go,out,clean⟩ := cleared (q := q) s hq ((min_le_right k n).trans (by unfold q; omega))
    ht (by unfold q; omega)
  rw [Nat.zero_add] at b
  refine ⟨xs,hx,_,_,run.trans (go b),?_,len,eq,out,clean⟩
  unfold q; omega

def front : Program .standard 345 :=
  (prepare.code 0).map (Relocate.instr upper 0 (exit 0)) ++ [.op (.copy 344 (upper 26))]

theorem front_size : front.length = 308 := by
  rw [front,List.length_append,List.length_map,Segment.length,prepare_size]; rfl

theorem front_good : Fixed front := by
  refine (mapped (prepare_good 0) 0).append ?_
  simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]

def packed (worker : Segment 345) := front ++ block 308 worker

theorem packed_good (h : worker.Good) : Fixed (packed worker) :=
  front_good.append (block_good h _)

theorem packed_size (worker : Segment 345) : (packed worker).length = 8912+worker.size := by
  rw [packed,List.length_append,front_size,block,List.length_append,body_size,List.length_append,
    Segment.length,List.length_cons,List.length_nil]
  omega

theorem packed_sites (worker : Segment 345) : Placed (packed worker) 308 worker := by
  have p := (At.whole (front ++ block 308 worker)).right
  rw [Nat.zero_add,front_size] at p
  exact place p

end DFVS.Flat.RecRAM
