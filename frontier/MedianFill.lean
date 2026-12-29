import Slots
import DFVS.RamMedianBounds

/-!
# A reverse scan for the median histogram

Read pairs backwards, so the arc events come first and each diagonal
record gives one vertex event. Register 6 holds the larger of the two
entry times before the test against the largest bin index. The scan
expects the live bins to have been cleared.
-/
namespace DFVS.Flat.MedianFill
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words WritesIn GraphAt)
open RamMedian (arcTime add)

/-- Registers 0 through 5 contain one, the cursor, its lower limit,
the entry-time base, the bin base and the largest bin index. The last
three registers hold the two keys or times and the bin count. -/
def program : Program .standard 9 := [
  .branch (.eq 1 2) 18,
  .op (.bin .sub 1 1 0), .op (.load 7 1),
  .op (.bin .sub 1 1 0), .op (.load 6 1),
  .op (.bin .add 6 6 3), .op (.load 6 6),
  .op (.bin .add 7 7 3), .op (.load 7 7),
  .branch (.lt 6 7) 11, .jump 12, .op (.copy 6 7),
  .branch (.lt 5 6) 0,
  .op (.bin .add 6 4 6), .op (.load 8 6),
  .op (.bin .add 8 8 0), .op (.store 6 8), .jump 0, .halt 0]

theorem fixed : program.length = 19 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  g : ℕ
  b : ℕ
  n : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

def Bank.data (r : Bank) : Data 9 :=
  ⟨![1,r.i,r.e,r.g,r.b,r.n,r.x,r.y,r.z],r.mem⟩

private def Bank.put (r : Bank) (u : Fin 9) (v : ℕ) :=
  match u.val with
  | 1 => {r with i := v}
  | 6 => {r with x := v}
  | 7 => {r with y := v}
  | 8 => {r with z := v}
  | _ => r

private theorem Bank.set (r : Bank) (u : Fin 9) (v : ℕ) (hu : u.val = 1 ∨ 6 ≤ u.val) :
    r.data.set u v = (r.put u v).data := by
  apply Data.ext
  · funext k
    fin_cases u <;> first | (exfalso; exact (by decide : ¬ _) hu) | (fin_cases k <;> rfl)
  · fin_cases u <;> rfl

abbrev Run (w pc : ℕ) (r : Bank) (p : ℕ) (s : Bank) (t : ℕ) :=
  Runs w program ⟨pc,r.data⟩ ⟨p,s.data⟩ t

variable {w pc p t b g n e i q u v x y z : ℕ} {r s : Bank} {M N : Mem}

private theorem load (a c : Fin 9) (h : program[pc]? = some (.op (.load a c)))
    (ha : a.val = 1 ∨ 6 ≤ a.val) (k : ℕ) (hk : r.mem (r.data.regs c) = k)
    (hr : Run w (pc+1) (r.put a k) p s t) : Run w pc r p s (t+1) := by
  refine hr.head _ _ _ _ (step_op (s := ⟨pc,r.data⟩) h ?_)
  rw [Op.eval_load,Bank.set _ _ _ ha,← hk]
  rfl

private theorem alu (op : BinOp) (a c d : Fin 9) (h : program[pc]? = some (.op (.bin op a c d)))
    (ha : a.val = 1 ∨ 6 ≤ a.val) (k : ℕ) (hk : op.eval (r.data.regs c) (r.data.regs d) = k)
    (hw : Fits w k) (hr : Run w (pc+1) (r.put a k) p s t) : Run w pc r p s (t+1) := by
  refine hr.head _ _ _ _ (step_op (s := ⟨pc,r.data⟩) h ?_)
  rw [Op.eval_bin,hk,Data.put_of_fits hw,Bank.set _ _ _ ha]

private theorem choose (r : Bank) (w : ℕ) :
    Run w 9 r 12 {r with x := max r.x r.y} 2 := by
  by_cases h : r.x < r.y
  · rw [max_eq_right h.le]
    refine Relation.RelatesInSteps.head _ ⟨11,r.data⟩ _ _ ?_ ?_
    · unfold Next
      rw [step_branch (c := .lt 6 7) (t := 11) rfl,if_pos (show (Cond.lt 6 7).Holds r.data from h)]
    apply Relation.RelatesInSteps.single
    refine step_op (s := ⟨11,r.data⟩) (o := .copy 6 7) rfl ?_
    rw [Op.eval_copy,Bank.set _ _ _ (by decide)]
    rfl
  rw [max_eq_left (le_of_not_gt h)]
  refine Relation.RelatesInSteps.head _ ⟨10,r.data⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .lt 6 7) (t := 11) rfl,if_neg (show ¬(Cond.lt 6 7).Holds r.data from h)]
  exact .single (step_jump (t := 12) rfl)

private theorem fetch (he : r.e ≤ i) (hi : r.i = i+2) (hw : Fits w (i+2))
    (hu : r.mem i = u) (hv : r.mem (i+1) = v) (ha : Fits w (u+r.g)) (hb : Fits w (v+r.g))
    (hx : r.mem (u+r.g) = x) (hy : r.mem (v+r.g) = y) :
    Run w 0 r 12 {r with i := i, x := max x y, y := y} 11 := by
  have start : Next w program ⟨0,r.data⟩ ⟨1,r.data⟩ := by
    unfold Next
    rw [step_branch (c := .eq 1 2) (t := 18) rfl,
      if_neg (show ¬(Cond.eq 1 2).Holds r.data from show r.i ≠ r.e by omega)]
  refine Relation.RelatesInSteps.head _ _ _ _ start ?_
  refine alu .sub 1 1 0 rfl (by decide) (i+1) (show r.i-1 = i+1 by omega)
    (hw.of_le (by omega)) ?_
  refine load 7 1 rfl (by decide) v hv ?_
  refine alu .sub 1 1 0 rfl (by decide) i (show i+1-1 = i by omega) (hw.of_le (by omega)) ?_
  refine load 6 1 rfl (by decide) u hu ?_
  refine alu .add 6 6 3 rfl (by decide) (u+r.g) rfl ha ?_
  refine load 6 6 rfl (by decide) x hx ?_
  refine alu .add 7 7 3 rfl (by decide) (v+r.g) rfl hb ?_
  refine load 7 7 rfl (by decide) y hy ?_
  exact choose {r with i := i,x := x,y := y} w

private theorem skip (h : r.n < r.x) (w : ℕ) : Run w 12 r 0 r 1 := by
  apply Relation.RelatesInSteps.single
  unfold Next
  rw [step_branch (c := .lt 5 6) (t := 0) rfl,if_pos (show (Cond.lt 5 6).Holds r.data from h)]

private theorem increment (h : r.x ≤ r.n) (ha : Fits w (r.b+r.x))
    (hz : r.mem (r.b+r.x) = z) (hw : Fits w (z+1)) :
    Run w 12 r 0 {r with mem := Function.update r.mem (r.b+r.x) (z+1),x := r.b+r.x, z := z+1} 6 := by
  have start : Next w program ⟨12,r.data⟩ ⟨13,r.data⟩ := by
    unfold Next
    rw [step_branch (c := .lt 5 6) (t := 0) rfl,
      if_neg (show ¬(Cond.lt 5 6).Holds r.data from not_lt_of_ge h)]
  refine Relation.RelatesInSteps.head _ _ _ _ start ?_
  refine alu .add 6 4 6 rfl (by decide) (r.b+r.x) rfl ha ?_
  refine load 8 6 rfl (by decide) z hz ?_
  refine alu .add 8 8 0 rfl (by decide) (z+1) rfl hw ?_
  let dst := {r with mem := Function.update r.mem (r.b+r.x) (z+1),x := r.b+r.x,z := z+1}
  have jmp : Next w program ⟨17,dst.data⟩ ⟨0,dst.data⟩ :=
    step_jump (s := ⟨17,dst.data⟩) (t := 0) rfl
  refine Relation.RelatesInSteps.head _ _ _ _ ?_ (.single jmp)
  exact step_op (p := program) (w := w) (s := ⟨16,{r with x := r.b+r.x,z := z+1}.data⟩) (o := .store 6 8) rfl rfl

variable {V : Type} {d : Indexed.Data V} {key a : V → ℕ}

private def bins (n : ℕ) (a : V → ℕ) (L : List (V × V)) :=
  (L.map (arcTime a)).foldr (add n) (fun _ => 0)

private theorem scan (hn : Keys.Names key q) (ha : ∀ v, M (key v+g) = a v)
    (hl : g+q ≤ e) (hw : Fits w (b+n+1)) (hz : ∀ j, j ≤ n → M (b+j) = 0)
    (L : List (V × V)) (he : e ≤ i) (hb : i+2*L.length ≤ b)
    (hr : Block.HoldsList i (Induce.words key L) M) :
    ∃ N x y z t, t ≤ 17*L.length ∧
      Run w 0 ⟨M,i+2*L.length,e,g,b,n,0,0,0⟩ 0 ⟨N,i,e,g,b,n,x,y,z⟩ t ∧
      WritesIn M N b (b+n+1) ∧ ∀ j, j ≤ n → N (b+j) = bins n a L j := by
  induction L generalizing i with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact ⟨M,0,0,0,0,le_rfl,.refl _,fun _ _ => rfl,hz⟩
  | cons p L ih =>
    rcases p with ⟨s,t⟩
    rw [List.length_cons,Nat.mul_succ] at hb ⊢
    obtain ⟨hs,ht,tail⟩ :=
      (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    obtain ⟨P,x,y,z,c,ct,go,fr,B⟩ := ih (i := i+2) (by omega) (by omega) tail
    rw [show i+2+2*L.length = i+(2*L.length+2) by omega] at go
    have h₁ := hn.lt s
    have h₂ := hn.lt t
    let j := max (a s) (a t)
    let R : Bank := ⟨P,i,e,g,b,n,j,a t,z⟩
    have jump : Run w 0 ⟨P,i+2,e,g,b,n,x,y,z⟩ 12 R 11 :=
      fetch he rfl (hw.of_le (by omega)) ((fr i (.inl (by omega))).trans hs)
        ((fr (i+1) (.inl (by omega))).trans ht)
        (hw.of_le (by dsimp; omega)) (hw.of_le (by dsimp; omega))
        ((fr (key s+g) (.inl (by omega))).trans (ha s)) ((fr (key t+g) (.inl (by omega))).trans (ha t))
    have eq : bins n a ((s,t)::L) = add n j (bins n a L) := rfl
    by_cases lj : j ≤ n
    · let k := bins n a L j
      have hk : k ≤ L.length := by
        unfold k bins
        rw [RamMedian.bin_count _ lj]
        exact List.countP_le_length.trans (by simp)
      have hit := increment (r := R) (z := k) lj (hw.of_le (by dsimp [R]; omega))
        (B j lj) (hw.of_le (by omega))
      let T := Function.update P (b+j) (k+1)
      refine ⟨T,b+j,a t,k+1,c+11+6,by omega,(go.trans jump).trans hit,fr.trans ?_,?_⟩
      · intro p hp
        exact Function.update_of_ne (by omega) _ _
      intro p hp
      rw [eq,add,if_pos lj]
      by_cases heq : p = j
      · subst p; simp only [T,Function.update_self]; rfl
      rw [Function.update_of_ne heq]
      exact (Function.update_of_ne (show b+p ≠ b+j by omega) _ _).trans (B p hp)
    · refine ⟨P,j,a t,z,c+11+1,by omega,(go.trans jump).trans (skip (r := R)
        (Nat.lt_of_not_ge lj) w),fr,?_⟩
      rw [eq,add,if_neg lj]
      exact B

private theorem packed (L K : List (V × V)) :
    Induce.words key (L++K) = Induce.words key L ++ Induce.words key K := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [Induce.words,ih]

theorem agreement (d : Indexed.Data V) (n : ℕ) (a : V → ℕ) :
    ((Induce.diag d.vs ++ d.es).map (arcTime a)).foldr (add n) (fun _ => 0) =
      (RamMedian.fill d n a).val := by
  rw [RamMedian.fill_eq,RamMedian.events,List.map_append,Induce.diag,List.map_map]
  have h : arcTime a ∘ (fun x : V => (x,x)) = a := by
    funext x
    simp [arcTime]
  rw [h]

def entry (M : Mem) (q b n g : ℕ) (d : Indexed.Data V) : State 9 :=
  ⟨0,(⟨M,8*q+2*(d.vs.length+d.es.length),8*q,g,b,n,0,0,0⟩ : Bank).data⟩

/-- An omitted event skips the five instructions for a bin update. -/
def cost (d : Indexed.Data V) := 17*(d.vs.length+d.es.length)+2

theorem cost_le (d : Indexed.Data V) : cost d ≤ 24*d.vol := by
  unfold cost Indexed.Data.vol
  omega

structure Filled (w q b n g : ℕ) (M N : Mem) (key : V → ℕ)
    (d : Indexed.Data V) (a : V → ℕ) : Prop where
  input : d.Valid ∧ Keys.Names key q ∧ d.vol ≤ q ∧ GraphAt M key d (8*q) ∧
    (∀ v, M (key v+g) = a v) ∧ (∀ i, i ≤ n → M (b+i) = 0)
  words : Words w N
  frame : WritesIn M N b (b+n+1)
  bins : ∀ i, i ≤ n → N (b+i) = (RamMedian.fill d n a).val i
  start : (entry M q b n g d).data.Bounded w
  trace : ∃ s t, t+1 ≤ cost d ∧ Runs w program (entry M q b n g d) s t ∧
    s.data.mem = N ∧ step w program s = .halt 1

theorem Filled.halt (h : Filled w q b n g M N key d a) :
    ∃ t ≤ cost d, run w program (cost d) (entry M q b n g d) = some (1,t) := by
  obtain ⟨s,t,ht,r,_,stop⟩ := h.trace
  exact ⟨t+1,ht,run_mono (Executes.of_runs r (Executes.halt stop)).run_eq ht⟩

theorem Filled.count (h : Filled w q b n g M N key d a) (hi : i ≤ n) :
    N (b+i) = (RamMedian.events d a).countP (fun j => decide (j = i)) := by
  rw [h.bins i hi,RamMedian.fill_eq,RamMedian.bin_count _ hi]

theorem Filled.bounded (h : Filled w q b n g M N key d a)
    {s : State 9} (hr : Runs w program (entry M q b n g d) s t) : s.data.Bounded w :=
  hr.bounded h.start

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words w M) (hg : GraphAt M key d (8*q)) (ha : ∀ v, M (key v+g) = a v)
    (hl : g+q ≤ 8*q) (hb : 14*q ≤ b) (hw : Fits w (b+n+1))
    (hz : ∀ i, i ≤ n → M (b+i) = 0) :
    ∃ N, Filled w q b n g M N key d a := by
  let L := Induce.diag d.vs ++ d.es
  have len : L.length = d.vs.length+d.es.length := by simp [L,Induce.diag]
  have hL : Block.HoldsList (8*q) (Induce.words key L) M := by
    rw [show L = Induce.diag d.vs ++ d.es from rfl,packed]
    exact hg
  unfold Indexed.Data.vol at hv
  have init : (entry M q b n g d).data.Bounded w := by
    refine ⟨?_,hm⟩
    intro j
    fin_cases j <;> apply hw.of_le <;> simp [entry,Bank.data] <;> omega
  obtain ⟨P,x,y,z,t,ht,go,fr,bits⟩ :=
    scan hn ha hl hw hz L le_rfl (by omega) hL
  rw [len] at go ht
  let B : Bank := ⟨P,8*q,8*q,g,b,n,x,y,z⟩
  have stop : Next w program ⟨0,B.data⟩ ⟨18,B.data⟩ := by
    unfold Next
    rw [step_branch (c := .eq 1 2) (t := 18) rfl,if_pos (by rfl)]
  have trace : Runs w program (entry M q b n g d) ⟨18,B.data⟩ (t+1) :=
    .tail _ _ _ _ go stop
  refine ⟨P,⟨hd,hn,hv,hg,ha,hz⟩,(trace.bounded init).2,fr,?_,init,_,_,by unfold cost; omega,trace,rfl,?_⟩
  · intro j hj
    rw [← agreement]
    exact bits j hj
  exact step_halt (s := ⟨18,B.data⟩) (i := 0) rfl

end DFVS.Flat.MedianFill
