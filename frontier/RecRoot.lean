import RecRun

/-! # From the standard input to the returned answer bank -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Arg Segment At Fixed)
open Slots (Words width BankAt GraphAt Space WritesIn Keep stride Reply)
open LinkFlow (Keeps)
open Indexed (Mask Division)
open Indexed.RecControl (Answer)
open Induce (childKey)

variable {Q : Program .standard 48} {pc w a b u t q j f k : ℕ} {worker : Segment 48}
  {y z : Data 48} {i r : Fin 48} {V : Type} {key : V → ℕ} {d : Indexed.Data V}
  {x : Answer V} {p : Division V}

open InitControl (task)
variable {n : ℕ} {es xs : List (Fin n × Fin n)}

def bootArgs : List (Arg 48) := [
  .copy 26 18,.copy 27 19,.copy 28 16,.copy 29 15,
  .const 30 14,.bin .mul 30 30 27,.copy 31 4,.copy 32 24,.copy 33 25]

def opening := LinkLaunch.launch.seq (Segment.assignments bootArgs)

def search (worker : Segment 48) := opening.seq (controller worker)

def program (worker : Segment 48) := (search worker).close 41

theorem start_size : opening.size = 267 := rfl

theorem program_size (worker : Segment 48) : (program worker).length = 8869+worker.size := by
  rw [program,Segment.close,List.length_append,Segment.length]
  change 267+(8600+worker.size+1)+1 = _
  omega

theorem fixed (h : worker.Good) : Fixed (program worker) :=
  Segment.close_fixed ((LinkLaunch.good.seq (Segment.assignments_good _)).seq (controller_good h)) _

theorem boot (s : LinkLaunch.Started es k xs y) :
    let q := n+es.length+1
    let t := task s.nodup k
    (Segment.assignments bootArgs).RunsTo (width q+2) y (Arg.eval y bootArgs) 9 ∧
      Entry q (stride q) t.fuel t.k Fin.val t.d (Arg.eval y bootArgs) := by
  intro q t
  have hi := (Dedup.room n es.length).mono (Nat.le_add_right _ 2)
  have ok : Arg.Safe (width q+2) y bootArgs := by
    simp [bootArgs,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,s.header.volume]
    unfold q Fits at *; omega
  have h4 : y.regs 4 = t.fuel := s.control.regs 4
  refine ⟨Segment.assign ok,⟨⟨s.header.volume,?_,h4,s.exponent,s.offset⟩,
    s.header.budget,?_,s.header.distinct⟩,s.graph,s.words⟩
  · simp [bootArgs,Arg.eval,Arg.value,Arg.assign,Arg.dest,Function.update,s.header.volume,stride,q]
  change y.regs 16 = (List.finRange n).length
  rw [s.header.vertices,List.length_finRange]

theorem boot_run (hp : ¬Q.ReadsWidth) (code : At Q 0 (opening.code 0))
    (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    ∃ (xs : List (Fin n × Fin n)), ∃ y u, Runs (width q+2) Q (State.init (Dedup.input es k)) ⟨opening.size,y⟩ u ∧
      u ≤ 117*q ∧ xs.length ≤ es.length ∧ (∀ e, e ∈ xs ↔ e ∈ es) ∧
      ∃ hx : xs.Nodup, let t := task hx k
      Entry q (stride q) t.fuel t.k Fin.val t.d y ∧ y.Bounded (width q+2) := by
  intro q
  obtain ⟨a,b⟩ := Segment.split (A := LinkLaunch.launch) (B := Segment.assignments bootArgs) code
  obtain ⟨xs,v,run,r⟩ := LinkLaunch.execute hp a es k
  obtain ⟨go,h⟩ := boot r
  rw [Nat.zero_add] at b
  have steps := go b
  refine ⟨xs,_,_,run.trans steps,?_,r.length,r.eq,r.nodup,h,steps.bounded r.bound⟩
  have l := LinkScale.time_le (n := n) r.length
  unfold LinkLaunch.time q
  omega

set_option maxHeartbeats 1100000 in
theorem raw (hp : ¬Q.ReadsWidth) (code : At Q 0 ((search worker).code 0))
    (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    ∃ z u, Visits q (min k n) Q opening.size worker (State.init (Dedup.input es k))
        ⟨(search worker).size,z⟩ u ∧ z.Bounded (width q+2) ∧
      ∃ (xs : List (Fin n × Fin n)) (hx : xs.Nodup),
      (∀ e, e ∈ xs ↔ e ∈ es) ∧ xs.length ≤ es.length ∧
      Slots.answer n es.length z.mem (z.regs 41) = (task hx k).search.val ∧
      u+1 ≤ 4*Raw.total es.length hx k := by
  intro q
  obtain ⟨a,b⟩ := Segment.split (A := opening) (B := controller worker) code
  rw [Nat.zero_add] at b
  obtain ⟨xs,y,u,go,le,len,eq,hx,s,bound⟩ := boot_run hp a es k
  let t := task hx k
  have hv : t.d.vol ≤ q := by
    change (InitControl.graph xs).vol ≤ _
    simp only [InitControl.graph,Indexed.Data.vol,List.length_finRange,q]
    omega
  have hn : Keys.Names (@Fin.val n) q := ⟨fun _ _ h => Fin.ext h,fun v => by unfold q; omega⟩
  have hf : t.fuel ≤ 2*q := by
    rw [show t = task hx k from rfl,InitControl.task_fuel]
    unfold InitControl.fuel q
    omega
  have pos : 0 < q := Nat.succ_pos _
  obtain ⟨z,m,vis,price,out,_⟩ := execute (sites b) hp t (le_refl (min k n)) hn hv
    ((min_le_right k n).trans (by unfold q; omega)) le_rfl (Slots.high pos hf) y s
  obtain ⟨last,r⟩ := finish (sites b) out pos
  have run := vis.seq (ordinary hp last)
  refine ⟨_,_,(Visits.boot start_size go).seq run,run.bounded hp bound,xs,hx,eq,len,?_,?_⟩
  · rw [r.flag]
    exact Slots.readback r.result
  simp only [Raw.total]
  unfold t at price
  omega

theorem deadline (hx : xs.Nodup) (k : ℕ) (h : xs.length ≤ es.length) :
    4*Raw.total es.length hx k ≤ 2^(k*logStar k+272*(k+1))*(n+es.length+1) := by
  refine (Nat.mul_le_mul_left 4 (Raw.deadline hx k h)).trans ?_
  rw [← Nat.mul_assoc,show 4 = 2^2 from rfl,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem solver (hw : worker.Good) (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    let Q := program worker
    ∃ z u, Visits q (min k n) Q opening.size worker (State.init (Dedup.input es k))
        ⟨(search worker).size,z⟩ u ∧
      step (width q+2) Q ⟨(search worker).size,z⟩ = .halt (z.regs 41) ∧
      z.Bounded (width q+2) ∧
      Compression.Minimum (Indexed.relation n es) k
        ⟨(Slots.answer n es.length z.mem (z.regs 41)).map Indexed.read,u+1⟩ ∧
      u+1 ≤ 2^(k*logStar k+272*(k+1))*q ∧ 2^(width q+2) ≤ 1024*(q*q) := by
  intro q Q
  have whole := At.whole ((search worker).code 0 ++ [.halt 41])
  obtain ⟨z,u,run,bounded,xs,hx,eq,len,read,time⟩ := raw (fixed hw).2 whole.left es k
  have stop := whole.right.single
  rw [Nat.zero_add,Segment.length] at stop
  exact ⟨z,u,run,step_halt (s := ⟨(search worker).size,z⟩) (i := 41) stop,
    bounded,Raw.minimum hx eq k read,time.trans (deadline hx k len),
    LinkLaunch.capacity (Nat.succ_pos _)⟩

end DFVS.Flat.RecRAM
