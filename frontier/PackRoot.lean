import Copy
import InitControl
import Slots

/-!
# Packing the root graph from the initialized word RAM

One fixed program starts with zero registers and the dense input. The
two copies of the endpoint list use disjoint intervals, even when the
input and the final layout overlap. No external addresses or register
initialization are required.
-/
namespace DFVS.Flat.PackRoot
open Cslib.WordRAM
open Induce (Mem Writes)
open InitControl (input memory endpoints graph startArcs)
open Slots (width Words GraphAt)

/-- Registers 0 and 1 hold zero and one. The two copies use registers
2, 3, 4 and 5 exactly as in Copy.program. The final loop uses them for
the current vertex, the number of vertices, the output cursor and a
constant. -/
def program : Program .standard 6 := [
  -- 0. Read n,m and put q = n+m+1 in register 4.
  .op (.const 1 1), .op (.load 4 1), .op (.const 3 2), .op (.load 3 3),
  .op (.bin .add 4 4 3), .op (.bin .add 4 4 1),
  -- 6. The input starts at 6*(q+b), where b is the capped budget.
  .op (.const 2 3), .op (.load 2 2), .op (.bin .add 2 4 2),
  .op (.const 5 6), .op (.bin .mul 2 5 2),
  .op (.bin .add 3 3 3), .op (.bin .add 3 2 3),
  .op (.const 5 14), .op (.bin .mul 4 5 4), .op (.copy 5 0),
  -- 16. Copy into the scratch block at 14*q.
  .branch (.eq 2 3) 22, .op (.load 5 2), .op (.store 4 5),
  .op (.bin .add 2 2 1), .op (.bin .add 4 4 1), .jump 16,
  -- 22. Save the scratch end and set up the copy into the arc records.
  .op (.copy 3 4), .op (.load 4 1), .op (.const 2 2), .op (.load 2 2),
  .op (.bin .add 2 4 2), .op (.bin .add 2 2 1),
  .op (.bin .add 4 4 4), .op (.const 5 8), .op (.bin .mul 5 5 2),
  .op (.bin .add 4 5 4), .op (.const 5 14), .op (.bin .mul 2 5 2),
  .op (.copy 5 0),
  -- 35. Copy into 8*q+2*n.
  .branch (.eq 2 3) 41, .op (.load 5 2), .op (.store 4 5),
  .op (.bin .add 2 2 1), .op (.bin .add 4 4 1), .jump 35,
  -- 41. Put the first key, n and 8*q into registers 2, 3 and 4.
  .op (.copy 2 0), .op (.load 3 1), .op (.const 4 2), .op (.load 4 4),
  .op (.bin .add 4 3 4), .op (.bin .add 4 4 1), .op (.const 5 8),
  .op (.bin .mul 4 5 4),
  -- 49. Write a diagonal pair for each successive key.
  .branch (.eq 2 3) 56, .op (.store 4 2), .op (.bin .add 4 4 1),
  .op (.store 4 2), .op (.bin .add 4 4 1), .op (.bin .add 2 2 1),
  .jump 49, .halt 4]

theorem fixed : program.length = 57 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def cost (n m : ℕ) := 7*n+24*m+41

theorem cost_le (n m : ℕ) : cost n m ≤ 64*(n+m+1) := by unfold cost; omega

variable {w n m q i j k b l u a : ℕ} {M N : Mem} {s t : State 6}

private def move (i : ℕ) : Instr .standard 6 → Instr .standard 6
  | .jump target => .jump (i+target)
  | .branch c target => .branch c (i+target)
  | x => x

private def shift (i : ℕ) (x : State 6) : State 6 := ⟨i+x.pc,x.data⟩

private def shifted (i : ℕ) : Outcome 6 → Outcome 6
  | .next x => .next (shift i x)
  | .halt v => .halt v
  | .fault => .fault

private theorem fetch (hi : i = 16 ∨ i = 35) (hj : j < 6) :
    program[i+j]? = Copy.program[j]?.map (move i) := by
  have h : ∀ r : Fin 6, program[i+r.val]? = Copy.program[r.val]?.map (move i) := by
    intro r
    rcases hi with rfl|rfl <;> fin_cases r <;> rfl
  exact h ⟨j,hj⟩

private theorem translated (hi : i = 16 ∨ i = 35) (hs : s.pc < 6) :
    step w program (shift i s) = shifted i (step w Copy.program s) := by
  simp only [step,shift,fetch hi hs]
  cases Copy.program[s.pc]? with
  | none => rfl
  | some x =>
    cases x with
    | jump | halt | rand => rfl
    | op o => cases he : o.eval w s.data <;> simp [he,move,shifted,shift,Nat.add_assoc]
    | branch c target =>
      by_cases hc : c.Holds s.data <;> simp [hc,move,shifted,shift,Nat.add_assoc]

/-- A copy trace stops just before the standalone halt. The next
instruction in the enclosing program is the first of the next phase. -/
private theorem embed (hi : i = 16 ∨ i = 35) (go : Runs w Copy.program s t l) :
    Runs w program (shift i s) (shift i t) l := by
  induction go with
  | refl => exact .refl _
  | tail a b c l hbc ih =>
    refine .tail _ _ _ _ ih ?_
    unfold Next at hbc ⊢
    have hb : a.pc < 6 := by
      by_contra h
      by_cases h6 : a.pc = 6
      · rw [step_halt (i := 4) (by rw [h6]; rfl)] at hbc
        contradiction
      rw [step,List.getElem?_eq_none (show Copy.program.length ≤ a.pc by change 7 ≤ a.pc; omega)] at hbc
      contradiction
    rw [translated hi hb,hbc]
    rfl

private theorem assign {d : Data 6} (r : Fin 6) (v : ℕ)
    (h : program[i]? = some (.op (.const r v))) (fit : Fits w v)
    (g : Runs w program ⟨i+1,d.set r v⟩ t l) : Runs w program ⟨i,d⟩ t (l+1) :=
  g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h (Data.put_of_fits fit))

private theorem get {d : Data 6} (r a : Fin 6) (v : ℕ)
    (h : program[i]? = some (.op (.load r a))) (hv : d.mem (d.regs a) = v)
    (g : Runs w program ⟨i+1,d.set r v⟩ t l) : Runs w program ⟨i,d⟩ t (l+1) := by
  subst v
  exact g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h rfl)

private theorem copyReg {d : Data 6} (r a : Fin 6)
    (h : program[i]? = some (.op (.copy r a)))
    (g : Runs w program ⟨i+1,d.set r (d.regs a)⟩ t l) : Runs w program ⟨i,d⟩ t (l+1) :=
  g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h rfl)

private theorem calcWord {d : Data 6} (op : BinOp) (r a b : Fin 6) (v : ℕ)
    (h : program[i]? = some (.op (.bin op r a b)))
    (hv : op.eval (d.regs a) (d.regs b) = v) (fit : Fits w v)
    (g : Runs w program ⟨i+1,d.set r v⟩ t l) : Runs w program ⟨i,d⟩ t (l+1) := by
  subst v
  exact g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h (Data.put_of_fits fit))

private theorem last {d e : Data 6} (h : ∀ z, d.regs z = e.regs z) (hm : d.mem = e.mem) :
    Runs w program ⟨i,d⟩ ⟨i,e⟩ 0 := by
  rw [Data.ext (funext h) hm]
  exact .refl _

private theorem first (es : List (Fin n × Fin n)) (k : ℕ)
    (fit : Fits w (16*(n+es.length+1))) :
    Runs w program (State.init (input es k))
      ⟨16,(Copy.entry (memory es k) (startArcs n es.length k) (14*(n+es.length+1))
        (2*es.length)).data⟩ 16 := by
  let q := n+es.length+1
  let b := min k n
  have hb : b ≤ n := Nat.min_le_right _ _
  have hs : startArcs n es.length k = 6*(q+b) := by
    unfold q b startArcs InitControl.fuel
    omega
  have hq : 16*q = 16*(n+es.length+1) := rfl
  rw [← hq] at fit
  have hn : n+es.length+1 = q := rfl
  refine assign 1 1 rfl (fit.of_le (by omega)) ?_
  refine get 4 1 n rfl rfl ?_
  refine assign 3 2 rfl (fit.of_le (by omega)) ?_
  refine get 3 3 es.length rfl rfl ?_
  refine calcWord .add 4 4 3 (n+es.length) rfl rfl (fit.of_le (by omega)) ?_
  refine calcWord .add 4 4 1 q rfl rfl (fit.of_le (by omega)) ?_
  refine assign 2 3 rfl (fit.of_le (by omega)) ?_
  refine get 2 2 b rfl rfl ?_
  refine calcWord .add 2 4 2 (q+b) rfl rfl (fit.of_le (by omega)) ?_
  refine assign 5 6 rfl (fit.of_le (by omega)) ?_
  refine calcWord .mul 2 5 2 (startArcs n es.length k) rfl hs.symm (fit.of_le (by omega)) ?_
  refine calcWord .add 3 3 3 (2*es.length) rfl (two_mul _).symm (fit.of_le (by omega)) ?_
  refine calcWord .add 3 2 3 (startArcs n es.length k+2*es.length) rfl rfl (fit.of_le (by omega)) ?_
  refine assign 5 14 rfl (fit.of_le (by omega)) ?_
  refine calcWord .mul 4 5 4 (14*q) rfl rfl (fit.of_le (by omega)) ?_
  refine copyReg 5 0 rfl ?_
  refine last ?_ rfl
  intro z
  fin_cases z <;> rfl

private theorem second (x : ℕ) (hn : M 1 = n) (hm : M 2 = m)
    (hq : n+m+1 = q) (fit : Fits w (16*q)) :
    Runs w program ⟨22,(Copy.Bank.mk M a a (14*q+2*m) x).data⟩
      ⟨35,(Copy.entry M (14*q) (8*q+2*n) (2*m)).data⟩ 13 := by
  refine copyReg 3 4 rfl ?_
  refine get 4 1 n rfl hn ?_
  refine assign 2 2 rfl (fit.of_le (by omega)) ?_
  refine get 2 2 m rfl hm ?_
  refine calcWord .add 2 4 2 (n+m) rfl rfl (fit.of_le (by omega)) ?_
  refine calcWord .add 2 2 1 q rfl hq (fit.of_le (by omega)) ?_
  refine calcWord .add 4 4 4 (2*n) rfl (two_mul _).symm (fit.of_le (by omega)) ?_
  refine assign 5 8 rfl (fit.of_le (by omega)) ?_
  refine calcWord .mul 5 5 2 (8*q) rfl rfl (fit.of_le (by omega)) ?_
  refine calcWord .add 4 5 4 (8*q+2*n) rfl rfl (fit.of_le (by omega)) ?_
  refine assign 5 14 rfl (fit.of_le (by omega)) ?_
  refine calcWord .mul 2 5 2 (14*q) rfl rfl (fit.of_le (by omega)) ?_
  refine copyReg 5 0 rfl ?_
  refine last ?_ rfl
  intro z
  fin_cases z <;> rfl

private theorem third (x : ℕ) (hn : M 1 = n) (hm : M 2 = m)
    (hq : n+m+1 = q) (fit : Fits w (16*q)) :
    Runs w program ⟨41,(Copy.Bank.mk M a a b x).data⟩
      ⟨49,(Copy.Bank.mk M 0 n (8*q) 8).data⟩ 8 := by
  refine copyReg 2 0 rfl ?_
  refine get 3 1 n rfl hn ?_
  refine assign 4 2 rfl (fit.of_le (by omega)) ?_
  refine get 4 4 m rfl hm ?_
  refine calcWord .add 4 3 4 (n+m) rfl rfl (fit.of_le (by omega)) ?_
  refine calcWord .add 4 4 1 q rfl hq (fit.of_le (by omega)) ?_
  refine assign 5 8 rfl (fit.of_le (by omega)) ?_
  refine calcWord .mul 4 5 4 (8*q) rfl rfl (fit.of_le (by omega)) ?_
  refine last ?_ rfl
  intro z
  fin_cases z <;> rfl

private theorem store {d : Data 6}
    (h : program[i]? = some (.op (.store 4 2)))
    (g : Runs w program ⟨i+1,d.write (d.regs 4) (d.regs 2)⟩ t l) :
    Runs w program ⟨i,d⟩ t (l+1) :=
  g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h rfl)

private theorem pair (ha : a < n) (hn : Fits w n) (hi : Fits w (i+2)) :
    Runs w program ⟨49,(Copy.Bank.mk M a n i 8).data⟩
      ⟨49,(Copy.Bank.mk (Induce.storePair M i a a) (a+1) n (i+2) 8).data⟩ 7 := by
  let d := (Copy.Bank.mk M a n i 8).data
  have skip : Next w program ⟨49,d⟩ ⟨50,d⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 56) rfl,if_neg
      (show ¬(Cond.eq 2 3).Holds d from ha.ne)]
  refine Relation.RelatesInSteps.head _ _ _ _ skip ?_
  refine store rfl ?_
  refine calcWord .add 4 4 1 (i+1) rfl rfl (hi.of_le (by omega)) ?_
  refine store rfl ?_
  refine calcWord .add 4 4 1 (i+2) rfl rfl hi ?_
  refine calcWord .add 2 2 1 (a+1) rfl rfl (hn.of_le ha) ?_
  refine Relation.RelatesInSteps.head _ _ _ _ (step_jump (s := ⟨55,_⟩)
    (p := program) (t := 49) rfl) ?_
  refine last ?_ rfl
  intro z
  fin_cases z <;> rfl

private theorem pair_written (M : Mem) (i a : ℕ) :
    Writes M i [a,a] (Induce.storePair M i a a) := by
  constructor
  · rw [Block.holdsList_cons_iff,Block.holdsList_cons_iff]
    simp [Induce.storePair,Block.holdsList_nil]
  intro z hz
  change z < i ∨ i+2 ≤ z at hz
  rw [Induce.storePair,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

theorem diagonal (M : Mem) (L : List (Fin n)) (hn : Fits w n)
    (hi : Fits w (i+2*L.length)) (ha : a+L.length = n)
    (hk : ∀ t (ht : t < L.length), L[t].val = a+t) :
    ∃ N, Writes M i (Induce.words Fin.val (Induce.diag L)) N ∧
      Runs w program ⟨49,(Copy.Bank.mk M a n i 8).data⟩
        ⟨56,(Copy.Bank.mk N n n (i+2*L.length) 8).data⟩ (7*L.length+1) := by
  induction L generalizing M i a with
  | nil =>
    have : a = n := by simpa using ha
    subst a
    refine ⟨M,⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩,?_⟩
    apply Relation.RelatesInSteps.single
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 56) rfl,if_pos (by rfl)]
    rfl
  | cons x L ih =>
    have hx : x.val = a := hk 0 (by simp)
    have hk' : ∀ t (ht : t < L.length), L[t].val = a+1+t := by
      intro t ht
      rw [Nat.add_assoc,Nat.add_comm 1]
      exact hk (t+1) (Nat.succ_lt_succ ht)
    rw [List.length_cons] at hi ha ⊢
    obtain ⟨N,out,go⟩ := ih (i := i+2) (Induce.storePair M i a a) (hi.of_le (by omega))
      (by omega) hk'
    refine ⟨N,?_,?_⟩
    · simp only [Induce.diag,List.map_cons,Induce.words,hx]
      exact (pair_written M i a).append out
    rw [show i+2*(L.length+1) = i+2+2*L.length by omega,
      show 7*(L.length+1)+1 = 7+(7*L.length+1) by omega]
    exact (pair (by omega) hn (hi.of_le (by omega))).trans go

theorem endpoints_at (es : List (Fin n × Fin n)) (k : ℕ) :
    Block.HoldsList (startArcs n es.length k) (endpoints es) (memory es k) := by
  intro r
  change memory es k (startArcs n es.length k+r.val) = (endpoints es)[r.val]
  rw [InitControl.endpoint_at,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem r.isLt]
  rfl

theorem arcs_eq (es : List (Fin n × Fin n)) :
    Induce.arcs Fin.val (graph es) = endpoints es := by
  change Induce.words Fin.val es = endpoints es
  induction es with
  | nil => rfl
  | cons e es ih => simp [Induce.words,endpoints,ih]

theorem input_fits (es : List (Fin n × Fin n)) (k : ℕ) :
    InputFits (width (n+es.length+1)) (input es k) :=
  (InitControl.input_fits es k).mono (by unfold width InitControl.width; omega)

theorem bounded (es : List (Fin n × Fin n)) (k : ℕ)
    (go : Runs (width (n+es.length+1)) program (State.init (input es k)) s l) :
    s.data.Bounded (width (n+es.length+1)) := go.bounded_init (input_fits es k)

theorem room (hq : 0 < q) : Fits (width q) (16*q) := by
  apply (Slots.room hq (show 1 ≤ 2*q by omega)).of_le
  unfold Slots.stride
  omega

/-- The complete run starts at the standard input state. Only the
output block and the scratch copy of the endpoints may change. -/
structure Built (es : List (Fin n × Fin n)) (k : ℕ) (M : Mem) : Prop where
  trace : let q := n+es.length+1
          Runs (width q) program (State.init (input es k))
            ⟨56,(Copy.Bank.mk M n n (8*q+2*n) 8).data⟩ (cost n es.length-1)
  frame : let q := n+es.length+1
          ∀ z, (z < 8*q ∨ 8*q+2*n+2*es.length ≤ z) →
            (z < 14*q ∨ 14*q+2*es.length ≤ z) → M z = memory es k z

variable {es : List (Fin n × Fin n)}

theorem Built.halt (h : Built es k M) :
    let q := n+es.length+1
    run (width q) program (cost n es.length) (State.init (input es k)) =
      some (8*q+2*n,cost n es.length) := by
  intro q
  let y := (Copy.Bank.mk M n n (8*q+2*n) 8).data
  have hh : step (width q) program ⟨56,y⟩ = .halt (8*q+2*n) :=
    step_halt (s := ⟨56,y⟩) (i := 4) rfl
  have hr := (Executes.of_runs h.trace (Executes.halt hh)).run_eq
  rwa [Nat.sub_add_cancel (show 1 ≤ cost n es.length by unfold cost; omega)] at hr

theorem Built.words (h : Built es k M) : Words (width (n+es.length+1)) M :=
  (bounded es k h.trace).2

theorem build (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    ∃ M, Built es k M ∧ Words (width q) M ∧ GraphAt M Fin.val (graph es) (8*q) := by
  intro q
  have hq : n+es.length+1 = q := rfl
  have hw := room (show 0 < q by omega)
  have len := InitControl.endpoints_length es
  have hb : startArcs n es.length k + (endpoints es).length ≤ 14*q := by
    unfold startArcs InitControl.fuel
    omega
  have he : 8*q+2*n+(endpoints es).length ≤ 14*q := by omega
  have ht := hw.of_le (show 14*q+(endpoints es).length ≤ 16*q by omega)
  obtain ⟨A,ha⟩ := Copy.copy (endpoints_at es k) (.inl hb) (hw.of_le (by omega)) ht
  obtain ⟨B,hb'⟩ := Copy.copy ha.written.held (.inr he) ht (hw.of_le (by omega))
  have ha1 : A 1 = n := ha.written.away 1 (.inl (by omega))
  have ha2 : A 2 = es.length := ha.written.away 2 (.inl (by omega))
  have hb1 : B 1 = n := (hb'.written.away 1 (.inl (by omega))).trans ha1
  have hb2 : B 2 = es.length := (hb'.written.away 2 (.inl (by omega))).trans ha2
  obtain ⟨M,hM,tail⟩ := diagonal (i := 8*q) (a := 0) B (List.finRange n)
    (hw.of_le (by omega)) (hw.of_le (by simp only [List.length_finRange]; omega))
    (by simp) (by intro t ht; simp)
  rw [List.length_finRange] at tail
  have diag : Writes B (8*q) (Induce.vertices Fin.val (graph es)) M := hM
  have verts : (Induce.vertices Fin.val (graph es)).length = 2*n := by
    simp [graph]
  have result : GraphAt M Fin.val (graph es) (8*q) := by
    apply diag.held.append
    rw [verts,arcs_eq]
    exact hb'.written.held.frame (fun z hz _ => diag.away z (.inr (by omega)))
  have done : Built es k M := by
    constructor
    · obtain ⟨x,hx⟩ := ha.trace
      obtain ⟨y,hy⟩ := hb'.trace
      rw [len] at hx hy
      have c₁ := embed (.inl rfl) hx
      have c₂ := embed (.inr rfl) hy
      have beginRun := (first es k hw).trans c₁
      have middle := beginRun.trans (second x ha1 ha2 hq hw)
      have endRun := ((middle.trans c₂).trans (third y hb1 hb2 hq hw)).trans tail
      rw [show cost n es.length - 1 =
        16+(6*(2*es.length)+1)+13+(6*(2*es.length)+1)+8+(7*n+1) by unfold cost; omega]
      exact endRun
    intro _ z hz hz'
    rw [diag.away z (by omega),hb'.written.away z (by omega),ha.written.away z (by omega)]
  exact ⟨M,done,done.words,result⟩

end DFVS.Flat.PackRoot
