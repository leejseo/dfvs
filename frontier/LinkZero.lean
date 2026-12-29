import LinkPivot
import SplitPivot

/-!
# Linking the first split scan

The split routine normally suspends at PC 5 for a pivot query. Link
the first five instructions with an ordinary return, and use a
separate call at PC 5 after the six pivot workers and the decoder.
-/
namespace DFVS.Flat.LinkSplit
open Cslib.WordRAM
open Link (Arg Layout Segment)
open LinkPivot (Params)
open Induce (Mem Marks)
open Slots (width Words GraphAt)
open SplitStart (Bank)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ}
  {q k w u t : ℕ} {y z : Data 48} {M N : Mem}

/-- No jump in the suffix enters the first block or its first successor. -/
def Above (u : ℕ) : Instr .standard 13 → Prop
  | .branch _ t | .jump t => u < t
  | _ => True

private theorem past {s r : State 13} {P : Program .standard 13}
    (h : ∀ a ∈ P.drop u, Above u a) (hp : Next w P s r) (hr : r.pc ≤ u) :
    s.pc < u := by
  by_contra! bad
  unfold Next at hp
  cases e : P[s.pc]? with
  | none => simp [step,e] at hp
  | some i =>
    have target : Above u i := h i (List.mem_of_getElem? (i := s.pc-u) (by
      rw [List.getElem?_drop,Nat.add_sub_of_le bad,e]))
    cases i with
    | op a =>
      cases v : a.eval w s.data with
      | none => rw [step_op_fault e v] at hp; cases hp
      | some m =>
        rw [step_op e v] at hp
        cases hp
        simp only at hr
        omega
    | jump t =>
      rw [step_jump e] at hp
      cases hp
      exact Nat.not_lt.mpr hr target
    | branch c t =>
      rw [step_branch e] at hp
      cases hp
      change u < t at target
      simp only at hr
      split at hr <;> omega
    | halt d => rw [step_halt e] at hp; cases hp
    | rand a b => rw [step_rand e] at hp; cases hp

theorem shorten {s r : State 13} {P : Program .standard 13}
    (h : ∀ a ∈ P.drop u, Above u a) (go : Runs w P s r t) (hr : r.pc ≤ u) :
    Runs w (P.take u ++ [.halt 0]) s r t := by
  induction go with
  | refl => exact .refl _
  | tail i j m _ hop ih =>
    have hi := past h hop hr
    have lt : i.pc < P.length := by
      by_contra! bad
      simp [Next,step,List.getElem?_eq_none bad] at hop
    refine .tail _ _ _ _ (ih hi.le) ?_
    unfold Next step at hop ⊢
    rw [List.getElem?_append_left (by rw [List.length_take]; omega),
      List.getElem?_take_of_lt hi]
    exact hop

def zeros : Program .standard 13 := SplitStart.program.take 5 ++ [.halt 0]

theorem zeros_fixed : Link.Fixed zeros := by
  simp [zeros,SplitStart.program,Link.Fixed,Program.IsRandFree,Instr.IsRandFree,
    Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth,Op.bin]

theorem first (x a : Bank) (go : SplitStart.Run w 0 x 5 a t) :
    Runs w zeros ⟨0,x.data⟩ ⟨5,a.data⟩ t := by
  apply shorten _ go le_rfl
  simp [SplitStart.program,Above]

def layout := Layout.low (by decide : 13+2 ≤ 48)

def clearArgs : List (Arg 48) := [
  .const 0 0, .const 1 1, .const 2 2, .copy 3 20, .copy 4 23, .copy 5 20,
  .copy 6 19, .copy 7 18, .const 8 0, .const 9 0, .const 10 0, .const 11 0,
  .const 12 0, .const 13 0]

def clear := Link.call layout clearArgs zeros 0 0

theorem clear_good : clear.Good := Link.call_good _ _ zeros_fixed _ _

theorem params (s : Params y d q k)
    (a : ∀ i : Fin 48, 18 ≤ i.val → z.regs i = y.regs i) : Params z d q k :=
  ⟨(a 18 (by decide)).trans s.budget,(a 19 (by decide)).trans s.volume,
    (a 20 (by decide)).trans s.diag,(a 21 (by decide)).trans s.size,
    (a 22 (by decide)).trans s.endpos,(a 23 (by decide)).trans s.arcpos,
    (a 24 (by decide)).trans s.exponent,(a 25 (by decide)).trans s.ctrl⟩

structure Cleared (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ) (q k : ℕ) : Prop where
  regs : Params z d q k
  zero : Marks z.mem key Indexed.zero 0 (8*q)
  graph : GraphAt z.mem key d (8*q)
  words : Words (width q) z.mem
  frame : ∀ u, 3*q ≤ u → z.mem u = y.mem u

set_option maxHeartbeats 550000 in
theorem zero (s : Params y d q k) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hk : k ≤ q) (hm : Words (width q) y.mem)
    (hg : GraphAt y.mem key d (8*q)) :
    ∃ z, clear.RunsTo (width q) y z (16+2*(5*d.vs.length+2)) ∧ Cleared y z d key q k := by
  have hw : Store.width q ≤ width q := by unfold Store.width width; omega
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := Pivot.room hq
  have ok : Arg.Safe (width q) y clearArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,clearArgs]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := SplitStart.entry y.mem d q k
  have hx := SplitStart.entry_bounded y.mem d hm hv le_rfl hk hw
  have reg (j : Fin 13) :
      (Arg.eval y clearArgs).regs (layout.reg j) = x.data.regs j := by
    fin_cases j <;> first | rfl | simp [x,SplitStart.entry,Bank.data,layout,Layout.low,
      Arg.eval,Arg.assign,Arg.value,Arg.dest,clearArgs,Function.update,s.volume,
      s.diag,s.arcpos,s.budget]
  obtain ⟨T,a,b,r,hzero,g,frame,_,_⟩ :=
    SplitStart.prefixRun hd hn.inj hn.lt hv le_rfl hk hg hw
  let e := 8*q+2*d.vs.length
  let u : Bank := ⟨T,e,e,q,k,0,0,a,b,0⟩
  have go := first x u r
  have stop : step (width q) zeros ⟨5,u.data⟩ = .halt 0 :=
    step_halt (s := ⟨5,u.data⟩) (i := 0) rfl
  obtain ⟨z,run,_,mem,keep⟩ := Link.native (limit := 18) (by decide : 13+2 ≤ 48) (by decide)
    (by simp [clearArgs,Arg.dest]) zeros_fixed.2 ok hx reg rfl rfl go stop 0
  change z.mem = T at mem
  rw [Link.ticks,show clearArgs.length = 14 from rfl,show 14+2*(5*d.vs.length+1+1)+2 =
    16+2*(5*d.vs.length+2) by omega] at run
  refine ⟨z,run,params s (fun i hi => keep i hi (by omega)),?_,?_,?_,?_⟩
  all_goals rw [mem]
  · exact hzero
  · exact g
  · exact (go.bounded hx).2
  exact frame

end DFVS.Flat.LinkSplit
