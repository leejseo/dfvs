import Slots

/-!
# Isolating all vertices of a guess in one arc scan

The arc input and the mask bank may occur in either order below the
destination. The program copies exactly the pairs whose two mask bits
are both zero. It requires no initialized output or temporary array.
-/
namespace DFVS.Flat.GuessIsolate
open Cslib.WordRAM
open Induce (Mem words arcs Writes storePair)
open Slots (BankAt Words WritesIn)
open private pair blank from Induce

/-- Two constants, input cursor and end, output cursor, mask base,
two endpoint keys and two words for the mask reads and their union. -/
def program : Program .standard 10 := [
  .branch (.eq 2 3) 17,
  .op (.load 6 2), .op (.bin .add 2 2 1),
  .op (.load 7 2), .op (.bin .add 2 2 1),
  .op (.bin .add 8 6 5), .op (.load 8 8),
  .op (.bin .add 9 7 5), .op (.load 9 9),
  .op (.bin .or 8 8 9), .branch (.eq 8 0) 12, .jump 0,
  .op (.store 4 6), .op (.bin .add 4 4 1),
  .op (.store 4 7), .op (.bin .add 4 4 1),
  .jump 0, .halt 4]

theorem fixed : program.length = 18 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  j : ℕ
  g : ℕ
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ

def Bank.data (x : Bank) : Data 10 :=
  ⟨![0,1,x.i,x.e,x.j,x.g,x.u,x.v,x.a,x.b],x.mem⟩

private def Bank.put (x : Bank) (r : Fin 10) (n : ℕ) :=
  match r.val with
  | 2 => {x with i := n}
  | 4 => {x with j := n}
  | 6 => {x with u := n}
  | 7 => {x with v := n}
  | 8 => {x with a := n}
  | 9 => {x with b := n}
  | _ => x

private theorem Bank.set (x : Bank) (r : Fin 10) (n : ℕ)
    (hr : r.val = 2 ∨ r.val = 4 ∨ 6 ≤ r.val) : x.data.set r n = (x.put r n).data := by
  apply Data.ext
  · funext z
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) hr) | (fin_cases z <;> rfl)
  · fin_cases r <;> rfl

abbrev Run (w pc : ℕ) (x : Bank) (pc' : ℕ) (y : Bank) (t : ℕ) :=
  Runs w program ⟨pc,x.data⟩ ⟨pc',y.data⟩ t

variable {w pc pc' t i e j g u v a b q : ℕ} {x y : Bank} {M N : Mem}

private theorem load (r s : Fin 10) (n : ℕ) (hp : program[pc]? = some (.op (.load r s)))
    (hr : r.val = 2 ∨ r.val = 4 ∨ 6 ≤ r.val) (hn : x.mem (x.data.regs s) = n)
    (go : Run w (pc+1) (x.put r n) pc' y t) : Run w pc x pc' y (t+1) := by
  refine go.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_load,Bank.set _ _ _ hr,← hn]
  rfl

private theorem alu (op : BinOp) (r s d : Fin 10) (n : ℕ)
    (hp : program[pc]? = some (.op (.bin op r s d)))
    (hr : r.val = 2 ∨ r.val = 4 ∨ 6 ≤ r.val)
    (hn : op.eval (x.data.regs s) (x.data.regs d) = n) (hw : Fits w n)
    (go : Run w (pc+1) (x.put r n) pc' y t) : Run w pc x pc' y (t+1) := by
  refine go.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_bin,hn,Data.put_of_fits hw,Bank.set _ _ _ hr]

private theorem save (r : Fin 10) (n : ℕ) (hp : program[pc]? = some (.op (.store 4 r)))
    (hn : x.data.regs r = n) (go : Run w (pc+1) {x with mem := Function.update x.mem x.j n} pc' y t) :
    Run w pc x pc' y (t+1) := by
  subst n
  exact go.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp rfl)

private theorem bits (s r : Bool) :
    BinOp.or.eval s.toNat r.toNat = (s || r).toNat := by cases s <;> cases r <;> rfl

private theorem read (hi : x.i+2 ≤ x.e) (he : x.e ≤ x.j) (hw : Fits w (x.j+2))
    (hu : x.mem x.i = u) (hv : x.mem (x.i+1) = v)
    (lu : u+x.g < x.j) (lv : v+x.g < x.j) (s r : Bool)
    (hs : x.mem (u+x.g) = s.toNat) (hr : x.mem (v+x.g) = r.toNat) :
    Run w 0 x 10 ⟨x.mem,x.i+2,x.e,x.j,x.g,u,v,(s || r).toNat,r.toNat⟩ 10 := by
  have start : Next w program ⟨0,x.data⟩ ⟨1,x.data⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 17) rfl,
      if_neg (show ¬(Cond.eq 2 3).Holds x.data from show x.i ≠ x.e by omega)]
  have small (z : Bool) : Fits w z.toNat := hw.of_le (by cases z <;> simp)
  refine Relation.RelatesInSteps.head _ _ _ _ start ?_
  refine load 6 2 u rfl (by decide) hu ?_
  refine alu .add 2 2 1 (x.i+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 7 2 v rfl (by decide) hv ?_
  refine alu .add 2 2 1 (x.i+2) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine alu .add 8 6 5 (u+x.g) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 8 8 s.toNat rfl (by decide) hs ?_
  refine alu .add 9 7 5 (v+x.g) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 9 9 r.toNat rfl (by decide) hr ?_
  exact alu .or 8 8 9 (s || r).toNat rfl (by decide) (bits s r) (small _) (.refl _)

private theorem reject (x : Bank) (h : x.a ≠ 0) (w : ℕ) : Run w 10 x 0 x 2 := by
  have go : Next w program ⟨10,x.data⟩ ⟨11,x.data⟩ := by
    unfold Next
    rw [step_branch (c := .eq 8 0) (t := 12) rfl,if_neg (show ¬(Cond.eq 8 0).Holds x.data from h)]
  exact .head _ _ _ _ go (.single (step_jump (t := 0) rfl))

private theorem accept (x : Bank) (h : x.a = 0) (hw : Fits w (x.j+2)) :
    Run w 10 x 0 {x with mem := storePair x.mem x.j x.u x.v, j := x.j+2} 6 := by
  have go : Next w program ⟨10,x.data⟩ ⟨12,x.data⟩ := by
    unfold Next
    rw [step_branch (c := .eq 8 0) (t := 12) rfl,if_pos (show (Cond.eq 8 0).Holds x.data from h)]
  refine Relation.RelatesInSteps.head _ _ _ _ go ?_
  refine save 6 x.u rfl rfl ?_
  refine alu .add 4 4 1 (x.j+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine save 7 x.v rfl rfl ?_
  refine alu .add 4 4 1 (x.j+2) rfl (by decide) rfl hw ?_
  exact .single (step_jump (t := 0) rfl)

variable {V : Type} {key : V → ℕ} {I : Indexed.Mask V} {d : Indexed.Data V}

private def keep (I : Indexed.Mask V) (z : V × V) := !(I z.1 || I z.2)

private theorem scan (hn : Keys.Names key q) (L : List (V × V)) (x : Bank)
    (hr : Block.HoldsList x.i (words key L) x.mem)
    (hm : BankAt x.mem key I x.g) (hi : x.i+2*L.length = x.e)
    (he : x.e ≤ x.j) (hg : x.g+q ≤ x.j) (hw : Fits w (x.j+2*L.length)) :
    let out := words key (L.filter (keep I))
    ∃ y, Run w 0 x 17 y (12*L.length+2*out.length+1) ∧
      y.j = x.j+out.length ∧ Writes x.mem x.j out y.mem := by
  induction L generalizing x with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.filter_nil,words] at hi ⊢
    refine ⟨x,.single ?_,rfl,blank⟩
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 17) rfl,
      if_pos (show (Cond.eq 2 3).Holds x.data from hi)]
  | cons z L ih =>
    rcases z with ⟨s,r⟩
    rw [List.length_cons,Nat.mul_succ] at hi hw
    obtain ⟨hu,hv,tail⟩ := (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have lu := hn.lt s
    have lv := hn.lt r
    let y : Bank :=
      ⟨x.mem,x.i+2,x.e,x.j,x.g,key s,key r,(I s || I r).toNat,(I r).toNat⟩
    have head : Run w 0 x 10 y 10 :=
      read (by omega) he (hw.of_le (by omega)) hu hv (by omega) (by omega)
        (I s) (I r) (hm s) (hm r)
    let out := words key (L.filter (keep I))
    intro dst
    cases flag : (I s || I r) with
    | true =>
      have neq : ¬keep I (s,r) := by simp [keep,flag]
      have hd : dst = out := by unfold dst; rw [List.filter_cons_of_neg neq]
      have go := reject y (by simp [y,flag]) w
      obtain ⟨Z,rest,ptr,wr⟩ := ih y tail hm (by dsimp [y]; omega)
        he hg (hw.of_le (by dsimp [y]; omega))
      rw [hd,List.length_cons,show 12*(L.length+1)+2*out.length+1 =
        12+(12*L.length+2*out.length+1) by omega]
      exact ⟨Z,(head.trans go).trans rest,ptr,wr⟩
    | false =>
      have yes : keep I (s,r) := by simp [keep,flag]
      have hd : dst = [key s,key r] ++ out := by
        unfold dst
        rw [List.filter_cons_of_pos yes]
        rfl
      let Y := {y with mem := storePair x.mem x.j (key s) (key r), j := x.j+2}
      have go : Run w 10 y 0 Y 6 :=
        accept y (by simp [y,flag]) (hw.of_le (by dsimp [y]; omega))
      have wr : Writes x.mem x.j [key s,key r] Y.mem := pair _ _
      have recs : Block.HoldsList Y.i (words key L) Y.mem := by
        apply Block.HoldsList.frame tail
        intro a _ h
        rw [Induce.length_words] at h
        exact wr.away _ (.inl (by omega))
      have mask : BankAt Y.mem key I Y.g := by
        intro v
        have := hn.lt v
        exact (wr.away (key v+x.g) (.inl (by omega))).trans (hm v)
      obtain ⟨Z,rest,ptr,bits⟩ := ih Y recs mask (by dsimp [Y,y]; omega)
        (by dsimp [Y,y]; omega) (by dsimp [Y,y]; omega) (hw.of_le (by dsimp [Y,y]; omega))
      rw [hd,List.length_append,List.length_cons]
      change ∃ z, Run w 0 x 17 z (12*(L.length+1)+2*(2+out.length)+1) ∧
        z.j = x.j+(2+out.length) ∧ Writes x.mem x.j _ z.mem
      rw [show 12*(L.length+1)+2*(2+out.length)+1 =
        16+(12*L.length+2*out.length+1) by omega,← Nat.add_assoc x.j]
      exact ⟨Z,(head.trans go).trans rest,ptr,wr.append bits⟩

def entry (M : Mem) (i j g : ℕ) (d : Indexed.Data V) : State 10 :=
  ⟨0,(⟨M,i,i+2*d.es.length,j,g,0,0,0,0⟩ : Bank).data⟩

def time (d : Indexed.Data V) (I : Indexed.Mask V) :=
  12*d.es.length+4*(d.isolate I).val.es.length+2

def cost (d : Indexed.Data V) := 16*d.es.length+2

theorem size_le (d : Indexed.Data V) (I : Indexed.Mask V) :
    (d.isolate I).val.es.length ≤ d.es.length := by
  rw [Indexed.Data.val_isolate]
  exact List.length_filter_le _ _

theorem time_le (d : Indexed.Data V) (I : Indexed.Mask V) : time d I ≤ cost d := by
  have := size_le d I
  unfold time cost
  omega

theorem cost_le (d : Indexed.Data V) : cost d ≤ 18*d.es.length+2 := by
  unfold cost
  omega

theorem paid (d : Indexed.Data V) (I : Indexed.Mask V) :
    cost d ≤ 8*(d.isolate I).time := by
  rw [cost,Indexed.Data.time_isolate]
  omega

structure Built (w q i j g : ℕ) (M N : Mem) (key : V → ℕ)
    (d : Indexed.Data V) (I : Indexed.Mask V) : Prop where
  words : Words w N
  frame : WritesIn M N j (j+2*d.es.length)
  records : Block.HoldsList j (arcs key (d.isolate I).val) N
  written : Writes M j (arcs key (d.isolate I).val) N
  original : Block.HoldsList i (arcs key d) N
  mask : BankAt N key I g
  names : Keys.Names key q
  start : (entry M i j g d).data.Bounded w
  trace : ∃ s, Runs w program (entry M i j g d) s
    (12*d.es.length+4*(d.isolate I).val.es.length+1) ∧
    s.data.mem = N ∧ step w program s = .halt (j+2*(d.isolate I).val.es.length)

theorem Built.halt (h : Built w q i j g M N key d I) :
    run w program (cost d) (entry M i j g d) = some (j+2*(d.isolate I).val.es.length,time d I) := by
  obtain ⟨s,go,_,stop⟩ := h.trace
  exact run_mono (Executes.of_runs go (Executes.halt stop)).run_eq (time_le d I)

theorem Built.bounded (h : Built w q i j g M N key d I) {s : State 10}
    (r : Runs w program (entry M i j g d) s t) : s.data.Bounded w := r.bounded h.start

theorem Built.arcs (h : Built w q i j g M N key d I) :
    Block.HoldsList j (Induce.arcs key (d.isolate I).val) N := h.records

theorem execute (hn : Keys.Names key q) (hm : Words w M)
    (hr : Block.HoldsList i (arcs key d) M) (ha : BankAt M key I g)
    (hi : i+2*d.es.length ≤ j) (hg : g+q ≤ j) (hj : 2 ≤ j) (hw : Fits w (j+2*d.es.length)) :
    ∃ N, Built w q i j g M N key d I := by
  let x : Bank := ⟨M,i,i+2*d.es.length,j,g,0,0,0,0⟩
  have init : (entry M i j g d).data.Bounded w := by
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> apply hw.of_le <;> simp [entry,Bank.data] <;> omega
  obtain ⟨y,go,ptr,wr⟩ := scan hn d.es x hr ha rfl hi hg hw
  have eq : words key (d.es.filter (keep I)) = arcs key (d.isolate I).val := by
    rw [Indexed.Data.val_isolate]
    rfl
  rw [eq] at wr
  rw [eq,arcs,Induce.length_words] at ptr go
  have trace : Runs w program (entry M i j g d) ⟨17,y.data⟩
      (12*d.es.length+4*(d.isolate I).val.es.length+1) := by
    rw [show 4*(d.isolate I).val.es.length = 2*(2*(d.isolate I).val.es.length) by omega]
    exact go
  have fr : WritesIn M y.mem j (j+2*d.es.length) := by
    intro a h
    apply wr.away
    rw [arcs,Induce.length_words]
    have := size_le d I
    dsimp [x]
    omega
  refine ⟨y.mem,(trace.bounded init).2,fr,wr.held,wr,?_,?_,hn,init,_,trace,rfl,?_⟩
  · apply Block.HoldsList.frame hr
    intro z _ hz
    rw [arcs,Induce.length_words] at hz
    exact fr z (.inl (by omega))
  · exact ha.frame hn.lt (fr.keep (.inl hg))
  · change y.j = j+2*(d.isolate I).val.es.length at ptr
    rw [← ptr]
    exact step_halt (s := ⟨17,y.data⟩) (i := 4) rfl

end DFVS.Flat.GuessIsolate
