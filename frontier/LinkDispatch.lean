import LinkLaunch

/-!
# Controller dispatch on a raw edge list

The instruction at the split port jumps past the return sequence into
the next physical code fragment. At this point the graph, controller,
register values and width are the ones established by the input segment.
The empty case executes the complete controller return.
-/
namespace DFVS.Flat.LinkDispatch
open Cslib.WordRAM
open Link (At Segment)
open LinkLaunch (Started layout initial launch)
open Slots (width)

variable {w pc n k q : ℕ} {es xs : List (Fin n × Fin n)} {y : Data 48}
  {Q : Program .standard 48}

/-- Source location 48 maps to the first instruction after the linked
controller and its two-instruction result handler. -/
def worker := Control.program.set 2 (.jump 48)

theorem worker_length : worker.length = 47 := rfl

theorem worker_fixed : Link.Fixed worker := by
  simp [worker,Control.program,Link.Fixed,Program.IsRandFree,Instr.IsRandFree,
    Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth,Op.bin]

def dispatch : Segment 48 where
  size := 96
  code pc := Link.compile layout pc (pc+94) worker ++ [.op (.copy 6 13),.halt 6]
  length pc := by rw [List.length_append,Link.length,worker_length]; rfl

def front := launch.seq dispatch

theorem good : front.Good := by
  apply LinkLaunch.good.seq
  intro pc
  have a : Link.Fixed (Link.compile layout pc (pc+94) worker) :=
    ⟨Link.randFree _ _ _ worker_fixed.1,Link.noWidth _ _ _ worker_fixed.2⟩
  apply a.append
  simp [Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth]

theorem size : front.size = 354 := rfl

theorem linked (h : At Q pc (dispatch.code pc)) :
    Link.Linked layout pc (pc+94) worker Q ∧
    Q[pc+94]? = some (.op (.copy 6 13)) ∧ Q[pc+95]? = some (.halt 6) := by
  change At Q pc (Link.compile layout pc (pc+94) worker ++ [.op (.copy 6 13),.halt 6]) at h
  have tail := h.right
  rw [Link.length,worker_length] at tail
  exact ⟨h.left.linked,tail.cons.1,tail.cons.2.single⟩

private theorem pad (code : Q[pc]? = some (.op (.copy 13 13))) :
    Next w Q ⟨pc,y⟩ ⟨pc+1,y⟩ := by
  apply step_op (s := ⟨pc,y⟩) code
  rw [Op.eval_copy]
  congr 1
  apply Data.ext
  · funext i
    by_cases e : i = 13
    · subst i; simp
    simp [e]
  rfl

/-- A positive vertex count dispatches to the split code. None of
the six instructions modifies the machine data. -/
theorem split (h : Started es k xs y) (hn : 0 < n) :
    dispatch.RunsTo (width (n+es.length+1)+2) y y 6 := by
  intro Q pc atPC
  let w := width (n+es.length+1)+2
  have link := (linked atPC).1
  have e : y.regs 4 ≠ y.regs 0 := by
    rw [show y.regs 4 = (InitControl.task h.nodup k).fuel from h.control.regs 4,
      show y.regs 0 = 0 from h.control.regs 0,InitControl.task_fuel]
    exact Nat.succ_ne_zero _
  have a : ¬y.regs 0 < y.regs 5 := by
    rw [show y.regs 5 = Control.test (InitControl.task h.nodup k) from h.control.regs 5,
      InitControl.task_test]
    simp [Nat.ne_of_gt hn]
  obtain ⟨p0,n0⟩ := link (pc := 0) (i := .branch (.eq 4 0) 21) rfl
  obtain ⟨p1,n1⟩ := link (pc := 1) (i := .branch (.lt 0 5) 23) rfl
  obtain ⟨p2,n2⟩ := link (pc := 2) (i := .jump 48) rfl
  have b : Next w Q ⟨pc+1,y⟩ ⟨pc+2,y⟩ := by
    unfold Next
    rw [step_branch (s := ⟨pc+1,y⟩) (c := .eq 4 0) (t := pc+42) n0,
      if_neg (show ¬(Cond.eq 4 0).Holds y from e)]
  have c : Next w Q ⟨pc+3,y⟩ ⟨pc+4,y⟩ := by
    unfold Next
    rw [step_branch (s := ⟨pc+3,y⟩) (c := .lt 0 5) (t := pc+46) n1,
      if_neg (show ¬(Cond.lt 0 5).Holds y from a)]
  have d : Next w Q ⟨pc+5,y⟩ ⟨pc+96,y⟩ :=
    step_jump (s := ⟨pc+5,y⟩) (t := pc+96) n2
  exact .tail _ _ _ _ (.tail _ _ _ _ (.tail _ _ _ _ (.tail _ _ _ _
    (.tail _ _ _ _ (.tail _ _ _ _ (.refl _) (pad (pc := pc) p0)) b)
      (pad (pc := pc+2) p1)) c) (pad (pc := pc+4) p2)) d

private theorem local_empty (x : Control.Bank) (hf : x.fuel ≠ 0)
    (he : 0 < x.empty) (hp : x.sp = 0) :
    Runs w worker ⟨0,x.data⟩ ⟨46,x.data.set 6 1⟩ 5 ∧
      step w worker ⟨46,x.data.set 6 1⟩ = .halt 1 := by
  have a : Next w worker ⟨0,x.data⟩ ⟨1,x.data⟩ := by
    unfold Next
    rw [step_branch (c := .eq 4 0) (t := 21) rfl,if_neg (show ¬(Cond.eq 4 0).Holds x.data from hf)]
  have b : Next w worker ⟨1,x.data⟩ ⟨23,x.data⟩ := by
    unfold Next
    rw [step_branch (c := .lt 0 5) (t := 23) rfl,if_pos (show (Cond.lt 0 5).Holds x.data from he)]
  let z := x.data.set 6 1
  have c : Next w worker ⟨23,x.data⟩ ⟨24,z⟩ :=
    step_op (s := ⟨23,x.data⟩) (o := .copy 6 1) rfl rfl
  have d : Next w worker ⟨24,z⟩ ⟨25,z⟩ := step_jump (s := ⟨24,z⟩) rfl
  have e : Next w worker ⟨25,z⟩ ⟨46,z⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 0) (t := 46) rfl,if_pos (show (Cond.eq 2 0).Holds z from hp)]
  exact ⟨.tail _ _ _ _ (.tail _ _ _ _ (.tail _ _ _ _ (.tail _ _ _ _
    (.tail _ _ _ _ (.refl _) a) b) c) d) e,step_halt (s := ⟨46,z⟩) (i := 6) rfl⟩

theorem empty (h : Started es k xs y) (hn : n = 0) (code : At Q pc (dispatch.code pc)) :
    Executes (width (n+es.length+1)+2) Q ⟨pc,y⟩ 1 14 := by
  let w := width (n+es.length+1)
  let x := initial w h.nodup k y
  have hf : x.fuel ≠ 0 := by
    change (InitControl.task h.nodup k).fuel ≠ 0
    rw [InitControl.task_fuel]
    exact Nat.succ_ne_zero _
  have he : 0 < x.empty := by
    change 0 < Control.test (InitControl.task h.nodup k)
    rw [InitControl.task_test]
    simp [hn]
  obtain ⟨a,stop⟩ := local_empty (w := w) x hf he rfl
  obtain ⟨link,copy,halt⟩ := linked code
  obtain ⟨z,go,val,_⟩ := link.terminal (s := ⟨0,x.data⟩) (y := y) (LinkLaunch.room w) worker_fixed.2 h.rep.1 h.control a stop
  have c : Next (w+2) Q ⟨pc+94,z⟩ ⟨pc+95,z.set 6 1⟩ := by
    apply step_op (s := ⟨pc+94,z⟩) copy
    rw [Op.eval_copy,show z.regs 13 = 1 from val]
  have endStep : step (w+2) Q ⟨pc+95,z.set 6 1⟩ = .halt 1 :=
    step_halt (s := ⟨pc+95,z.set 6 1⟩) halt
  exact Executes.of_runs (.tail _ _ _ _ go c) (Executes.halt endStep)

/-- The entire prefix has a precise fall-through target in any program
whose code starts with it. The empty case returns instead. -/
theorem execute (hp : ¬Q.ReadsWidth) (code : At Q 0 (front.code 0))
    (es : List (Fin n × Fin n)) (k : ℕ) :
    let W := width (n+es.length+1)+2
    let s := State.init (r := 48) (Dedup.input es k)
    ∃ xs y, Started es k xs y ∧
      (0 < n → Runs W Q s ⟨front.size,y⟩ (LinkLaunch.time n es.length xs.length+6)) ∧
      (n = 0 → Executes W Q s 1 (LinkLaunch.time n es.length xs.length+14)) := by
  obtain ⟨a,b⟩ := Segment.split (A := launch) (B := dispatch) code
  obtain ⟨xs,y,go,h⟩ := LinkLaunch.execute hp a es k
  exact ⟨xs,y,h,fun hn => go.trans (split h hn b),fun hn => Executes.of_runs go (empty h hn b)⟩

theorem time_le {m l : ℕ} (h : l ≤ m) : LinkLaunch.time n m l+14 ≤ 122*(n+m+1) := by
  have := LinkScale.time_le (n := n) h
  unfold LinkLaunch.time
  omega

end DFVS.Flat.LinkDispatch
