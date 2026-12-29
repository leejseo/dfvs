import NetLayout
import MedianClear

/-!
# The reverse network and the initial flow array

Reverse every triple without changing its position among the wires.
The separate zeroing call uses the histogram clearing program and
reserves one word immediately after the flow array.
-/
namespace DFVS.Flat.FlowReverse
open Cslib.WordRAM
open Induce (Mem Writes)
open Slots (Words WritesIn)

variable {V E : Type} {g : Flow.Network V E} {key : V → ℕ}
  {L : List E} {M N : Mem} {w c r fb : ℕ}

/-- The available space for the flow array includes a final unused word. -/
def zeroCost (L : List E) := MedianClear.cost L.length

theorem zeroCost_eq (L : List E) : zeroCost L = 4*L.length+6 := by
  unfold zeroCost MedianClear.cost
  omega

structure Zeroed (w fb : ℕ) (M N : Mem) (L : List E) : Prop where
  words : Words w N
  frame : WritesIn M N fb (fb+L.length+1)
  flow : Block.HoldsList fb (L.map (fun _ => 0)) N
  cleared : MedianClear.Cleared w fb L.length M N

theorem Zeroed.halt (h : Zeroed w fb M N L) :
    run w MedianClear.program (zeroCost L) ⟨0,MedianClear.bank M fb (fb+L.length+1)⟩ =
      some (0,zeroCost L) := h.cleared.halt

theorem zero (L : List E) (hm : Words w M) (hw : Fits w (fb+L.length+1)) :
    ∃ N, Zeroed w fb M N L := by
  obtain ⟨P,h⟩ := MedianClear.execute hm hw
  refine ⟨P,h.words,h.frame,?_,h⟩
  intro i
  have hi : i.val < L.length := by simpa using i.isLt
  change P (fb+i.val) = (L.map (fun _ => (0 : ℕ)))[i.val]
  rw [h.zero _ hi.le,List.getElem_map]

/-- The increment in register zero is initialized only after the
end test. Registers 1 and 2 delimit the input triples, 3 points to
the first free output word, and 4 through 6 hold one triple. -/
def program : Program .standard 7 := [
  .branch (.eq 1 2) 15, .op (.const 0 1),
  .op (.load 4 1), .op (.bin .add 1 1 0),
  .op (.load 5 1), .op (.bin .add 1 1 0),
  .op (.load 6 1), .op (.bin .add 1 1 0),
  .op (.store 3 5), .op (.bin .add 3 3 0),
  .op (.store 3 4), .op (.bin .add 3 3 0),
  .op (.store 3 6), .op (.bin .add 3 3 0),
  .jump 0, .halt 3]

theorem fixed : program.length = 16 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  j : ℕ
  one : ℕ
  u : ℕ
  v : ℕ
  k : ℕ

def Bank.data (x : Bank) : Data 7 :=
  ⟨![x.one,x.i,x.e,x.j,x.u,x.v,x.k],x.mem⟩

private def Bank.put (x : Bank) (a : Fin 7) (n : ℕ) : Bank :=
  match a.val with
  | 0 => {x with one := n}
  | 1 => {x with i := n}
  | 2 => {x with e := n}
  | 3 => {x with j := n}
  | 4 => {x with u := n}
  | 5 => {x with v := n}
  | _ => {x with k := n}

private theorem Bank.set (x : Bank) (a : Fin 7) (n : ℕ) : x.data.set a n = (x.put a n).data := by
  apply Data.ext
  · funext z; fin_cases a <;> fin_cases z <;> rfl
  fin_cases a <;> rfl

abbrev Run (w p : ℕ) (x : Bank) (p' : ℕ) (y : Bank) (t : ℕ) :=
  Runs w program ⟨p,x.data⟩ ⟨p',y.data⟩ t

variable {p p' t i e j u v k : ℕ} {x y : Bank}

private theorem load (a : Fin 7) (n : ℕ) (hp : program[p]? = some (.op (.load a 1)))
    (hn : x.mem x.i = n) (go : Run w (p+1) (x.put a n) p' y t) : Run w p x p' y (t+1) := by
  refine go.head _ _ _ _ (step_op (s := ⟨p,x.data⟩) hp ?_)
  rw [Op.eval_load,Bank.set,← hn]
  rfl

private theorem inc (a : Fin 7) (n : ℕ) (hp : program[p]? = some (.op (.bin .add a a 0)))
    (hn : x.data.regs a + x.data.regs 0 = n) (hw : Fits w n)
    (go : Run w (p+1) (x.put a n) p' y t) : Run w p x p' y (t+1) := by
  refine go.head _ _ _ _ (step_op (s := ⟨p,x.data⟩) hp ?_)
  change x.data.put w a (x.data.regs a + x.data.regs 0) = _
  rw [hn,Data.put_of_fits hw,Bank.set]

private theorem save (a : Fin 7) (n : ℕ) (hp : program[p]? = some (.op (.store 3 a)))
    (hn : x.data.regs a = n)
    (go : Run w (p+1) {x with mem := Function.update x.mem x.j n} p' y t) :
    Run w p x p' y (t+1) := by
  subst n
  exact go.head _ _ _ _ (step_op (s := ⟨p,x.data⟩) hp rfl)

private def triple (M : Mem) (j u v k : ℕ) :=
  Function.update (Induce.storePair M j v u) (j+2) k

private theorem store (M : Mem) (j u v k : ℕ) : Writes M j [v,u,k] (triple M j u v k) := by
  constructor
  · rw [Block.holdsList_cons_iff,Block.holdsList_cons_iff,Block.holdsList_cons_iff]
    simp [triple,Induce.storePair,Block.holdsList_nil]
  intro z hz
  change z < j ∨ j+3 ≤ z at hz
  rw [triple,Induce.storePair,Function.update_of_ne (by omega),
    Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

private theorem tick (hi : x.i+3 ≤ x.e) (hl : x.e ≤ x.j) (hw : Fits w (x.j+3))
    (hu : x.mem x.i = u) (hv : x.mem (x.i+1) = v) (hk : x.mem (x.i+2) = k) :
    Run w 0 x 0 ⟨triple x.mem x.j u v k,x.i+3,x.e,x.j+3,1,u,v,k⟩ 15 := by
  have first : Next w program ⟨0,x.data⟩ ⟨1,x.data⟩ := by
    unfold Next
    rw [step_branch (c := .eq 1 2) (t := 15) rfl,
      if_neg (show ¬(Cond.eq 1 2).Holds x.data from show x.i ≠ x.e by omega)]
  have one : Next w program ⟨1,x.data⟩ ⟨2,(x.put 0 1).data⟩ := by
    refine step_op (s := ⟨1,x.data⟩) (o := .const 0 1) rfl ?_
    rw [Op.eval_const,Data.put_of_fits (hw.of_le (show 1 ≤ x.j+3 by omega)),Bank.set]
  refine Relation.RelatesInSteps.head _ _ _ _ first (.head _ _ _ _ one ?_)
  refine load 4 u rfl hu ?_
  refine inc 1 (x.i+1) rfl rfl (hw.of_le (by omega)) ?_
  refine load 5 v rfl hv ?_
  refine inc 1 (x.i+2) rfl rfl (hw.of_le (by omega)) ?_
  refine load 6 k rfl hk ?_
  refine inc 1 (x.i+3) rfl rfl (hw.of_le (by omega)) ?_
  refine save 5 v rfl rfl ?_
  refine inc 3 (x.j+1) rfl rfl (hw.of_le (by omega)) ?_
  refine save 4 u rfl rfl ?_
  refine inc 3 (x.j+2) rfl rfl (hw.of_le (by omega)) ?_
  refine save 6 k rfl rfl ?_
  refine inc 3 (x.j+3) rfl rfl hw ?_
  exact .single (step_jump (t := 0) rfl)

private theorem scan (L : List E) (x : Bank)
    (hs : Block.HoldsList x.i (L.flatMap (NetLayout.record key g)) x.mem)
    (he : x.i+3*L.length = x.e) (hl : x.e ≤ x.j) (hw : Fits w (x.j+3*L.length)) :
    ∃ y, Run w 0 x 15 y (15*L.length+1) ∧ y.j = x.j+3*L.length ∧
      Writes x.mem x.j (L.flatMap (NetLayout.record key g.reverse)) y.mem := by
  induction L generalizing x with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.flatMap_nil] at he ⊢
    refine ⟨x,.single ?_,rfl,Block.holdsList_nil _ _,fun _ _ => rfl⟩
    unfold Next
    rw [step_branch (c := .eq 1 2) (t := 15) rfl,
      if_pos (show (Cond.eq 1 2).Holds x.data from he)]
  | cons z L ih =>
    rw [List.length_cons,Nat.mul_succ] at he hw
    obtain ⟨hu,hv,hk,tail⟩ :=
      (Block.holdsList_cons_iff.mp hs).imp_right fun hh =>
        (Block.holdsList_cons_iff.mp hh).imp_right Block.holdsList_cons_iff.mp
    change Block.HoldsList (x.i+3) (L.flatMap (NetLayout.record key g)) x.mem at tail
    let T := triple x.mem x.j (key (g.tail z)) (key (g.head z)) (g.cap z)
    let X : Bank := ⟨T,x.i+3,x.e,x.j+3,1,key (g.tail z),key (g.head z),g.cap z⟩
    have first : Run w 0 x 0 X 15 := tick (by omega) hl (hw.of_le (by omega)) hu hv hk
    have wr := store x.mem x.j (key (g.tail z)) (key (g.head z)) (g.cap z)
    have next : Block.HoldsList X.i (L.flatMap (NetLayout.record key g)) X.mem := by
      apply Block.HoldsList.frame tail
      intro j _ h
      rw [NetLayout.length] at h
      exact wr.away _ (.inl (by omega))
    obtain ⟨y,go,out,fr⟩ := ih X next (by dsimp [X]; omega)
      (by dsimp [X]; omega) (hw.of_le (by dsimp [X]; omega))
    rw [List.length_cons,show 15*(L.length+1)+1 = 15+(15*L.length+1) by omega,
      show x.j+3*(L.length+1) = x.j+3+3*L.length by omega,List.flatMap_cons]
    exact ⟨y,first.trans go,out,wr.append fr⟩

def entry (M : Mem) (c r : ℕ) (L : List E) : State 7 :=
  ⟨0,(⟨M,c,c+3*L.length,r,0,0,0,0⟩ : Bank).data⟩

def cost (L : List E) := 15*L.length+2

theorem cost_le (L : List E) : cost L ≤ 17*L.length+3 := by
  unfold cost
  omega

structure Built (w c r : ℕ) (M N : Mem) (key : V → ℕ) (g : Flow.Network V E) (L : List E) :
    Prop where
  words : Words w N
  frame : WritesIn M N r (r+3*L.length)
  records : Block.HoldsList r (L.flatMap (NetLayout.record key g.reverse)) N
  original : Block.HoldsList c (L.flatMap (NetLayout.record key g)) N
  start : (entry M c r L).data.Bounded w
  trace : ∃ s, Runs w program (entry M c r L) s (15*L.length+1) ∧
    s.data.mem = N ∧ step w program s = .halt (r+3*L.length)

theorem Built.halt (h : Built w c r M N key g L) :
    run w program (cost L) (entry M c r L) = some (r+3*L.length,cost L) := by
  obtain ⟨s,go,_,stop⟩ := h.trace
  exact (Executes.of_runs go (Executes.halt stop)).run_eq

theorem Built.bounded (h : Built w c r M N key g L) {s : State 7}
    (hr : Runs w program (entry M c r L) s t) : s.data.Bounded w := hr.bounded h.start

theorem execute (hm : Words w M) (hs : Block.HoldsList c (L.flatMap (NetLayout.record key g)) M)
    (hl : c+3*L.length ≤ r) (hw : Fits w (r+3*L.length)) :
    ∃ N, Built w c r M N key g L := by
  let x : Bank := ⟨M,c,c+3*L.length,r,0,0,0,0⟩
  have init : (entry M c r L).data.Bounded w := by
    refine ⟨?_,hm⟩
    intro j
    fin_cases j <;> apply hw.of_le <;> simp [entry,Bank.data] <;> omega
  obtain ⟨y,go,endp,wr⟩ := scan L x hs rfl hl hw
  have frame : WritesIn M y.mem r (r+3*L.length) := by
    intro j hj
    apply wr.away
    rw [NetLayout.length]
    exact hj
  refine ⟨y.mem,(go.bounded init).2,frame,wr.held,?_,init,_,go,rfl,?_⟩
  · apply Block.HoldsList.frame hs
    intro j _ h
    rw [NetLayout.length] at h
    exact frame _ (.inl (by omega))
  · change y.j = r+3*L.length at endp
    rw [← endp]
    exact step_halt (s := ⟨15,y.data⟩) (i := 3) rfl

end DFVS.Flat.FlowReverse
