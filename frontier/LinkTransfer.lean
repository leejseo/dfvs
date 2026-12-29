import LinkCall
import WorkTransfer

/-!
# One linked program for the three transfers of a disjoint query

Registers 12 through 16 initially contain q, n, m, the input arc
address i and the lower bank width w. A shift computes the high bank
offset. Register 17 carries Copy's return address to GuessIsolate.
Register 18 retains the end of the filtered graph during the final
Scatter. The allocation is independent of the graph and its sizes.
-/
namespace DFVS.Flat.LinkTransfer
open Cslib.WordRAM
open Link (Layout Segment Arg)
open Induce (Mem vertices)
open WorkMemory (pair)
open WorkTransfer (shift)
open Slots (Words BankAt width)
open Indexed (Mask)

variable {V : Type} {d : Indexed.Data V} {M A B P T : Mem} {key : V → ℕ}
  {I R : Mask V} {q i n m s : ℕ} {y z : Data 19}

def shiftArgs : List (Arg 19) := [.const 17 1,.bin .shiftLeft 16 17 16]

def copyArgs : List (Arg 19) := [
  .const 0 0,.const 1 1,.const 2 8,.bin .mul 2 2 12,
  .const 3 2,.bin .mul 3 3 13,.bin .add 3 2 3,
  .bin .add 4 16 2,.const 5 0,.const 6 0]

def isolateArgs : List (Arg 19) := [
  .const 0 0,.const 1 1,.copy 2 15,.const 3 2,.bin .mul 3 3 14,
  .bin .add 3 2 3,.copy 4 17,.const 5 0,.const 6 0,
  .const 7 0,.const 8 0,.const 9 0,.const 10 0]

def scatterArgs : List (Arg 19) := [
  .const 0 1,.const 1 8,.bin .mul 1 1 12,
  .const 2 2,.bin .mul 2 2 13,.bin .add 2 1 2,
  .const 3 5,.bin .mul 3 3 12,.const 4 14,.bin .mul 4 4 12,
  .bin .add 4 16 4,.const 5 0,.const 6 0,.const 7 0,.const 8 0]

def copyCall := Link.call (Layout.low (by decide : 6+2 ≤ 19)) copyArgs Copy.program 0 17
def isolateCall :=
  Link.call (Layout.low (by decide : 10+2 ≤ 19)) isolateArgs GuessIsolate.program 0 18
def scatterCall := Link.call (Layout.low (by decide : 8+2 ≤ 19)) scatterArgs Scatter.program 0 17

def transfer :=
  (((Segment.assignments shiftArgs).seq copyCall).seq isolateCall).seq scatterCall

def program := transfer.close 18

theorem good : transfer.Good := by
  have c : copyCall.Good := Link.call_good _ _ Copy.fixed.2 _ _
  have g : isolateCall.Good := Link.call_good _ _ GuessIsolate.fixed.2 _ _
  have s : scatterCall.Good := Link.call_good _ _ Scatter.fixed.2 _ _
  exact (((Segment.assignments_good shiftArgs).seq c).seq g).seq s

theorem fixed : program.length = 117 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨?_,Segment.close_fixed good 18⟩
  rw [program,Segment.close,List.length_append,transfer.length]
  rfl

structure Header (y : Data 19) (q i n m s : ℕ) : Prop where
  volume : y.regs 12 = q
  vertices : y.regs 13 = n
  arcs : y.regs 14 = m
  input : y.regs 15 = i
  offset : y.regs 16 = s

private theorem Header.frame {r : Fin 19} (h : Header y q i n m s) (hr : 17 ≤ r.val)
    (away : ∀ j : Fin 19, 12 ≤ j.val → j ≠ r → z.regs j = y.regs j) :
    Header z q i n m s := by
  have keep (j : Fin 19) (l : 12 ≤ j.val) (u : j.val ≤ 16) :
      z.regs j = y.regs j := away _ l (by omega)
  exact ⟨(keep 12 (by decide) (by decide)).trans h.volume,
    (keep 13 (by decide) (by decide)).trans h.vertices,
    (keep 14 (by decide) (by decide)).trans h.arcs,
    (keep 15 (by decide) (by decide)).trans h.input,
    (keep 16 (by decide) (by decide)).trans h.offset⟩

private theorem shiftRun (h : Header y q i n m (width q)) :
    (Segment.assignments shiftArgs).RunsTo (width q+1) y (Arg.eval y shiftArgs) 2 ∧
    Header (Arg.eval y shiftArgs) q i n m (shift q) := by
  have s : Fits (width q+1) (2^width q) := by
    unfold Fits; rw [pow_succ]; have := Nat.two_pow_pos (width q); omega
  have ok : Arg.Safe (width q+1) y shiftArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,shiftArgs,Arg.assign,Arg.dest,
      Function.update,h.offset,Nat.one_shiftLeft,s,fits_one]
  refine ⟨Segment.assign ok,?_,?_,?_,?_,?_⟩
  all_goals simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,shiftArgs,Function.update,
    h.volume,h.vertices,h.arcs,h.input,h.offset,Nat.one_shiftLeft,shift]

private theorem copyRun (h : Header y q i d.vs.length d.es.length (shift q))
    (hv : d.vol ≤ q) (hm : Words (width q+1) y.mem)
    (trace : Copy.Copied (width q+1) y.mem P (8*q) (shift q+8*q) (vertices key d)) :
    ∃ z, copyCall.RunsTo (width q+1) y z (10+2*(12*d.vs.length+2)+2) ∧
      z.mem = P ∧ z.regs 17 = shift q+8*q+2*d.vs.length ∧
      Header z q i d.vs.length d.es.length (shift q) := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi : Fits (width q+1) (shift q+14*q) := WorkMemory.fits (WorkTransfer.room hq)
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q+1) y copyArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,copyArgs,Arg.assign,Arg.dest,
      Function.update,h.volume,h.vertices,h.offset]
    all_goals repeat' first | constructor | exact hi.of_le (by omega)
  let x := (Copy.entry y.mem (8*q) (shift q+8*q) (2*d.vs.length)).data
  have hx : x.Bounded (width q+1) := by
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> apply hi.of_le <;> simp [x,Copy.entry,Copy.Bank.data] <;> omega
  have reg (j : Fin 6) :
      (Arg.eval y copyArgs).regs ((Layout.low (by decide : 6+2 ≤ 19)).reg j) = x.regs j := by
    fin_cases j <;> simp [x,Copy.entry,Copy.Bank.data,Layout.low,Arg.eval,Arg.assign,
      Arg.value,Arg.dest,copyArgs,Function.update,h.volume,h.vertices,h.offset]
  have base : (Arg.eval y copyArgs).regs (Layout.low (by decide : 6+2 ≤ 19)).base = 0 := rfl
  obtain ⟨last,run⟩ := trace.trace
  rw [Induce.length_vertices] at run
  let t := (⟨P,8*q+2*d.vs.length,8*q+2*d.vs.length,shift q+8*q+2*d.vs.length,last⟩ :
    Copy.Bank).data
  have stop : step (width q+1) Copy.program ⟨6,t⟩ = .halt (shift q+8*q+2*d.vs.length) :=
    step_halt (s := ⟨6,t⟩) (i := 4) rfl
  obtain ⟨z,steps,val,mem,away⟩ := Link.native (limit := 12) (by decide : 6+2 ≤ 19)
    (by decide) (by simp [copyArgs,Arg.dest]) Copy.fixed.2.2 ok hx reg base rfl run stop 17
  rw [show 6*(2*d.vs.length)+1 = 12*d.vs.length+1 by omega] at steps
  exact ⟨z,steps,mem,val,h.frame (by decide) away⟩


def endGraph (q : ℕ) (d : Indexed.Data V) (I : Mask V) :=
  shift q+8*q+2*d.vs.length+2*(d.isolate I).val.es.length

private theorem isolateRun (h : Header y q i d.vs.length d.es.length (shift q))
    (hq : 0 < q) (hi : Fits (width q) (i+2*d.es.length))
    (ptr : y.regs 17 = shift q+8*q+2*d.vs.length)
    (trace : GuessIsolate.Built (width q+1) q i (shift q+8*q+2*d.vs.length) 0 y.mem T key d I) :
    ∃ z, isolateCall.RunsTo (width q+1) y z (13+2*GuessIsolate.time d I+2) ∧
      z.mem = T ∧ z.regs 18 = endGraph q d I ∧ Header z q i d.vs.length d.es.length (shift q) := by
  have top : Fits (width q+1) (i+2*d.es.length) := hi.mono (by omega)
  have two : Fits (width q+1) 2 := ((WorkTransfer.room hq).of_le (by omega)).mono (by omega)
  have ok : Arg.Safe (width q+1) y isolateArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,isolateArgs,Arg.assign,Arg.dest,
      Function.update,h.arcs,h.input]
    all_goals repeat' first | constructor | exact top.of_le (by omega) | exact two.of_le (by omega)
  let x := (GuessIsolate.entry y.mem i (shift q+8*q+2*d.vs.length) 0 d).data
  have reg (j : Fin 10) :
      (Arg.eval y isolateArgs).regs ((Layout.low (by decide : 10+2 ≤ 19)).reg j) = x.regs j := by
    fin_cases j <;> simp [x,GuessIsolate.entry,GuessIsolate.Bank.data,Layout.low,Arg.eval,Arg.assign,
      Arg.value,Arg.dest,isolateArgs,Function.update,h.arcs,h.input,ptr]
  have base : (Arg.eval y isolateArgs).regs (Layout.low (by decide : 10+2 ≤ 19)).base = 0 := rfl
  obtain ⟨t,run,mem,stop⟩ := trace.trace
  obtain ⟨z,steps,val,eq,away⟩ := Link.native (limit := 12) (by decide : 10+2 ≤ 19)
    (by decide) (by simp [isolateArgs,Arg.dest]) GuessIsolate.fixed.2.2 ok trace.start
    reg base rfl run stop 18
  exact ⟨z,steps,eq.trans mem,val,h.frame (by decide) away⟩

private theorem scatterRun (h : Header y q i d.vs.length d.es.length (shift q))
    (hv : d.vol ≤ q) (hm : Words (width q+1) y.mem)
    (trace : Scatter.Copied (width q+1) y.mem B key d R q (8*q) (5*q) (shift q+14*q)) :
    ∃ z, scatterCall.RunsTo (width q+1) y z (15+2*(9*d.vs.length+2)+2) ∧
      z.mem = B ∧ z.regs 17 = 1 ∧ z.regs 18 = y.regs 18 ∧
      Header z q i d.vs.length d.es.length (shift q) := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi : Fits (width q+1) (shift q+14*q) := WorkMemory.fits (WorkTransfer.room hq)
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q+1) y scatterArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,scatterArgs,Arg.assign,Arg.dest,
      Function.update,h.volume,h.vertices,h.offset]
    all_goals repeat' first | constructor | exact hi.of_le (by omega)
  let x := (Scatter.entry y.mem d (8*q) (5*q) (shift q+14*q)).data
  have hx : x.Bounded (width q+1) := by
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> apply hi.of_le <;> simp [x,Scatter.entry,Scatter.bank] <;> omega
  have reg (j : Fin 8) :
      (Arg.eval y scatterArgs).regs ((Layout.low (by decide : 8+2 ≤ 19)).reg j) = x.regs j := by
    fin_cases j <;> simp [x,Scatter.entry,Scatter.bank,Layout.low,Arg.eval,Arg.assign,
      Arg.value,Arg.dest,scatterArgs,Function.update,h.volume,h.vertices,h.offset]
  have base : (Arg.eval y scatterArgs).regs (Layout.low (by decide : 8+2 ≤ 19)).base = 0 := rfl
  obtain ⟨t,run,mem,ret⟩ := trace.trace
  have stop : step (width q+1) Scatter.program ⟨9,t⟩ = .halt 1 := by
    rw [← ret]
    exact step_halt (s := ⟨9,t⟩) (i := 0) rfl
  obtain ⟨z,steps,val,eq,away⟩ := Link.native (limit := 12) (by decide : 8+2 ≤ 19)
    (by decide) (by simp [scatterArgs,Arg.dest]) Scatter.fixed.2.2 ok hx reg base rfl run stop 17
  exact ⟨z,steps,eq.trans mem,val,away 18 (by decide) (by decide),h.frame (by decide) away⟩

def time (d : Indexed.Data V) (I : Mask V) :=
  42*d.vs.length+24*d.es.length+8*(d.isolate I).val.es.length+59

theorem time_le (d : Indexed.Data V) (I : Mask V) :
    time d I ≤ 2*WorkTransfer.cost d+47 := by
  have := GuessIsolate.size_le d I
  unfold time WorkTransfer.cost GuessIsolate.cost
  omega

theorem time_vol (d : Indexed.Data V) (I : Mask V) : time d I ≤ 59*d.vol := by
  have := GuessIsolate.size_le d I
  unfold time Indexed.Data.vol
  omega

/-- A transfer segment works at any code placement. The external inputs
are five registers and the two initial memory banks. Every worker's
entire register image is set by the program itself. -/
theorem simulate (h : Header y q i d.vs.length d.es.length (width q))
    (hy : y.Bounded (width q+1)) (hm : y.mem = pair (width q) M A)
    (hv : d.vol ≤ q) (hi : Fits (width q) (i+2*d.es.length))
    (sent : WorkTransfer.Sent q i M A B key d I R) :
    ∃ z, transfer.RunsTo (width q+1) y z (time d I-1) ∧ z.mem = pair (width q) M B ∧
      z.regs 17 = 1 ∧ z.regs 18 = endGraph q d I ∧
      Header z q i d.vs.length d.es.length (shift q) := by
  obtain ⟨P,T,copy,isolate,scatter⟩ := sent.trace
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  let u := Arg.eval y shiftArgs
  have mem : u.mem = pair (width q) M A := (Arg.mem ..).trans hm
  have wu : Words (width q+1) u.mem := by rw [show u.mem = y.mem from Arg.mem ..]; exact hy.2
  obtain ⟨prep,uh⟩ := shiftRun h
  rw [← mem] at copy
  obtain ⟨x,c,mx,ptr,xh⟩ := copyRun uh hv wu copy
  rw [← mx] at isolate
  obtain ⟨t,g,mt,last,th⟩ := isolateRun xh hq hi ptr isolate
  have wt : Words (width q+1) t.mem := by rw [mt]; exact isolate.words
  rw [← mt] at scatter
  obtain ⟨z,s,mz,ret,save,zh⟩ := scatterRun th hv wt scatter
  refine ⟨z,?_,mz,ret,save.trans last,zh⟩
  have all := ((prep.seq c).seq g).seq s
  unfold GuessIsolate.time at all
  unfold time
  convert all using 1
  · rfl
  omega

/-- The same transfer closed by a single halt. -/
structure Sent (q i : ℕ) (y : Data 19) (M A B : Mem) (key : V → ℕ)
    (d : Indexed.Data V) (I R : Mask V) : Prop where
  payload : WorkTransfer.Sent q i M A B key d I R
  trace : ∃ z, Runs (width q+1) program ⟨0,y⟩ ⟨116,z⟩ (time d I-1) ∧
    z.mem = pair (width q) M B ∧ z.regs 17 = 1 ∧ z.regs 18 = endGraph q d I ∧
    z.Bounded (width q+1)
  halt : run (width q+1) program (time d I) ⟨0,y⟩ = some (endGraph q d I,time d I)

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (ha : Words (width q) A) (hg : WorkTransfer.Source q i M key d)
    (hx : BankAt M key I 0) (hr : BankAt M key R (5*q))
    (h : Header y q i d.vs.length d.es.length (width q)) (hy : y.Bounded (width q+1))
    (mem : y.mem = pair (width q) M A) :
    ∃ B, Sent q i y M A B key d I R := by
  obtain ⟨B,payload⟩ := WorkTransfer.execute hd hn hv hm ha hg hx hr
  obtain ⟨z,r,mz,ok,stop,_⟩ := simulate h hy mem hv hg.limit payload
  have go : Runs (width q+1) program ⟨0,y⟩ ⟨116,z⟩ (time d I-1) :=
    r (Link.At.left (Link.At.whole (transfer.code 0 ++ [.halt 18])))
  have halt := r.close 18
  rw [stop,show time d I-1+1 = time d I by unfold time; omega] at halt
  exact ⟨B,payload,⟨z,go,mz,ok,stop,go.bounded hy⟩,halt.run_eq⟩


/-- Entry configuration with the five external parameters and otherwise
zero registers. No cursor, product, shift or worker register is supplied. -/
def input (q i : ℕ) (d : Indexed.Data V) (M A : Mem) : Data 19 :=
  ⟨![0,0,0,0,0,0,0,0,0,0,0,0,q,d.vs.length,d.es.length,i,width q,0,0],pair (width q) M A⟩

theorem input_bounded (hv : d.vol ≤ q) (hm : Words (width q) M) (ha : Words (width q) A)
    (hi : Fits (width q) (i+2*d.es.length)) :
    (input q i d M A).Bounded (width q+1) := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  unfold Indexed.Data.vol at hv
  have hw := WorkTransfer.room hq
  refine ⟨?_,WorkMemory.widen (WorkMemory.words hm ha)⟩
  intro r
  apply Fits.mono (w := width q) _ (by omega)
  have vol : Fits (width q) q := hw.of_le (by omega)
  have n : Fits (width q) d.vs.length := hw.of_le (by omega)
  have m : Fits (width q) d.es.length := hw.of_le (by omega)
  have pos : Fits (width q) i := hi.of_le (by omega)
  fin_cases r <;> first | exact fits_zero _ | exact fits_self _ | exact vol | exact n | exact m | exact pos

theorem launch (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (ha : Words (width q) A) (hg : WorkTransfer.Source q i M key d)
    (hx : BankAt M key I 0) (hr : BankAt M key R (5*q)) :
    ∃ B, Sent q i (input q i d M A) M A B key d I R :=
  execute hd hn hv hm ha hg hx hr ⟨rfl,rfl,rfl,rfl,rfl⟩ (input_bounded hv hm ha hg.limit) rfl

end DFVS.Flat.LinkTransfer
