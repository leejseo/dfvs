import Induce
import DFVS.RamRestore

/-!
# The two vertex scans in indexed restoration

Mode 0 emits the keys of the selected vertices in record order. Mode 1
prepares a single insertion, counting the output mask while writing it,
then tests the trial budget. The graph and the input mask are read only.
-/

namespace DFVS.Flat.Reinsert
open Cslib.WordRAM
open Induce (Mem Marks Writes vertices words diag)
open Indexed (Mask Code cup single)

/-- Registers 0 and 1 hold constants. Registers 2 and 3 delimit the
remaining records, 4 and 5 address the mask and output, 6 and 7 hold the
budget and pivot key, 8 counts set bits, 9 through 11 are scratch words,
and 12 selects the scan. -/
def program : Program .standard 13 := [
  .branch (.eq 2 3) 19, .op (.load 9 2),
  .op (.bin .add 2 2 1), .op (.bin .add 2 2 1),
  .op (.bin .add 10 9 4), .op (.load 11 10), .branch (.eq 12 0) 15,
  -- Insertion. Compare before storing and counting the new bit.
  .branch (.eq 9 7) 9, .jump 10, .op (.copy 11 1),
  .op (.bin .add 10 9 5), .op (.store 10 11), .branch (.eq 11 0) 0,
  .op (.bin .add 8 8 1), .jump 0,
  -- Extraction. Append only if the input bit is set.
  .branch (.eq 11 0) 0, .op (.store 5 9), .op (.bin .add 5 5 1), .jump 0,
  -- Finish. Return the list endpoint or the budget test bit.
  .branch (.eq 12 0) 23, .branch (.lt 6 8) 22, .halt 1, .halt 0, .halt 5]

theorem fixed : program.length = 24 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  h : ℕ
  g : ℕ
  j : ℕ
  pivot : ℕ
  count : ℕ
  u : ℕ
  ptr : ℕ
  bit : ℕ
  mode : ℕ

def Bank.data (b : Bank) : Data 13 :=
  ⟨![0,1,b.i,b.e,b.h,b.g,b.j,b.pivot,b.count,b.u,b.ptr,b.bit,b.mode],b.mem⟩

private def Bank.put (b : Bank) (r : Fin 13) (v : ℕ) :=
  match r.val with
  | 2 => {b with i := v}
  | 5 => {b with g := v}
  | 8 => {b with count := v}
  | 9 => {b with u := v}
  | 10 => {b with ptr := v}
  | 11 => {b with bit := v}
  | _ => b

private def writable (r : Fin 13) : Prop :=
  r.val = 2 ∨ r.val = 5 ∨ (8 ≤ r.val ∧ r.val ≤ 11)

private instance (r : Fin 13) : Decidable (writable r) := by unfold writable; infer_instance

private theorem Bank.set (b : Bank) (r : Fin 13) (v : ℕ) (hr : writable r) :
    b.data.set r v = (b.put r v).data := by
  apply Data.ext
  · funext s
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) hr) | (fin_cases s <;> rfl)
  · fin_cases r <;> rfl

abbrev Run (w pc : ℕ) (x : Bank) (q : ℕ) (y : Bank) (steps : ℕ) :=
  Runs w program ⟨pc,x.data⟩ ⟨q,y.data⟩ steps

variable {w pc q t : ℕ} {x y : Bank}

private theorem jump (hp : program[pc]? = some (.jump 0))
    (r : Run w 0 x q y t) : Run w pc x q y (t+1) :=
  r.head _ _ _ _ (step_jump (s := ⟨pc,x.data⟩) hp)

private theorem test (c : Cond 13) (j : ℕ) (hp : program[pc]? = some (.branch c j))
    (hc : c.Holds x.data) (r : Run w j x q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) hp,if_pos hc]

private theorem skip (c : Cond 13) (j : ℕ) (hp : program[pc]? = some (.branch c j))
    (hc : ¬c.Holds x.data) (r : Run w (pc+1) x q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) hp,if_neg hc]

private theorem load (a b : Fin 13) (v : ℕ) (hp : program[pc]? = some (.op (.load a b)))
    (ha : writable a) (hv : x.mem (x.data.regs b) = v)
    (r : Run w (pc+1) (x.put a v) q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_load, Bank.set _ _ _ ha,← hv]
  rfl

private theorem plus (a b c : Fin 13) (v : ℕ)
    (hp : program[pc]? = some (.op (.bin .add a b c)))
    (ha : writable a)
    (hv : x.data.regs b + x.data.regs c = v) (hw : Fits w v)
    (r : Run w (pc+1) (x.put a v) q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  change Data.put w x.data a (x.data.regs b + x.data.regs c) = _
  rw [hv,Data.put_of_fits hw, Bank.set _ _ _ ha]

private theorem save (p a : Fin 13) (i v : ℕ) (hp : program[pc]? = some (.op (.store p a)))
    (hi : x.data.regs p = i) (hv : x.data.regs a = v)
    (r : Run w (pc+1) {x with mem := Function.update x.mem i v} q y t) :
    Run w pc x q y (t+1) := by
  subst i v
  exact r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp rfl)

private theorem copy (a b : Fin 13)
    (hp : program[pc]? = some (.op (.copy a b)))
    (ha : writable a)
    (r : Run w (pc+1) (x.put a (x.data.regs b)) q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_copy,Bank.set _ _ _ ha]

variable {M N : Mem} {i e h g j a b c u p m r R : ℕ}

private theorem fetch (hi : i+2 ≤ e) (hw : Fits w e)
    (hu : M i = u) (hl : u+h < i) (s : Bool) (hs : M (u+h) = s.toNat) :
    Run w 0 ⟨M,i,e,h,g,j,p,c,a,b,r,m⟩ 6
      ⟨M,i+2,e,h,g,j,p,c,u,u+h,s.toNat,m⟩ 6 := by
  refine skip (.eq 2 3) 19 rfl (show i ≠ e by omega) ?_
  refine load 9 2 u rfl (by decide) hu ?_
  refine plus 2 2 1 (i+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine plus 2 2 1 (i+2) rfl (by decide) rfl (hw.of_le hi) ?_
  refine plus 10 9 4 (u+h) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  exact load 11 10 s.toNat rfl (by decide) hs (.refl _)

private theorem pivot (s : Bool) :
    Run w 6 ⟨M,i,e,h,g,j,p,c,u,b,s.toNat,1⟩ 10
      ⟨M,i,e,h,g,j,p,c,u,b,(decide (u=p) || s).toNat,1⟩ 3 := by
  refine skip (.eq 12 0) 15 rfl (by decide : (1:ℕ) ≠ 0) ?_
  by_cases eq : u = p
  · simp only [eq,decide_true,Bool.true_or]
    refine test (.eq 9 7) 9 rfl rfl ?_
    exact copy 11 1 rfl (by decide) (.refl _)
  simp only [decide_eq_false eq,Bool.false_or]
  refine skip (.eq 9 7) 9 rfl eq ?_
  exact .single (step_jump (t := 10) rfl)

private theorem mark (s : Bool) (hg : Fits w (u+g)) (hc : Fits w (c+1)) :
    Run w 10 ⟨M,i,e,h,g,j,p,c,u,b,s.toNat,1⟩ 0
      ⟨Function.update M (u+g) s.toNat,i,e,h,g,j,p,c+s.toNat,u,u+g,s.toNat,1⟩
      (3+2*s.toNat) := by
  cases s with
  | false =>
    refine plus 10 9 5 (u+g) rfl (by decide) rfl hg ?_
    refine save 10 11 (u+g) 0 rfl rfl rfl ?_
    exact test (.eq 11 0) 0 rfl rfl (.refl _)
  | true =>
    refine plus 10 9 5 (u+g) rfl (by decide) rfl hg ?_
    refine save 10 11 (u+g) 1 rfl rfl rfl ?_
    refine skip (.eq 11 0) 0 rfl (by decide : (1:ℕ) ≠ 0) ?_
    refine plus 8 8 1 (c+1) rfl (by decide) rfl hc ?_
    exact jump rfl (.refl _)

private theorem emit (s : Bool) (hg : Fits w (g+1)) :
    Run w 6 ⟨M,i,e,h,g,0,0,0,u,b,s.toNat,0⟩ 0
      ⟨if s then Function.update M g u else M,i,e,h,g+s.toNat,0,0,0,u,b,s.toNat,0⟩
      (2+3*s.toNat) := by
  cases s with
  | false =>
    refine test (.eq 12 0) 15 rfl rfl ?_
    exact test (.eq 11 0) 0 rfl rfl (.refl _)
  | true =>
    refine test (.eq 12 0) 15 rfl rfl ?_
    refine skip (.eq 11 0) 0 rfl (by decide : (1:ℕ) ≠ 0) ?_
    refine save 5 9 g u rfl rfl rfl ?_
    refine plus 5 5 1 (g+1) rfl (by decide) rfl hg ?_
    exact jump rfl (.refl _)

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {X W : Mask V} {v : V}

/-- Exact footprint of the mark stores, including holes in the key space. -/
private structure Patched (M N : Mem) (key : V → ℕ) (W : Mask V)
    (g : ℕ) (L : List V) : Prop where
  at_key : ∀ z ∈ L, N (key z+g) = (W z).toNat
  away : ∀ z, (∀ x ∈ L, z ≠ key x+g) → N z = M z

private theorem Patched.cons {L : List V} {x : V}
    (t : Patched (Function.update M (key x+g) (W x).toNat) N key W g L)
    (hk : Function.Injective key) : Patched M N key W g (x::L) := by
  constructor
  · intro z hz
    by_cases hmem : z ∈ L
    · exact t.at_key z hmem
    obtain rfl := (List.mem_cons.mp hz).resolve_right hmem
    rw [t.away (key z+g) (fun y hy eq => hmem ((hk (Nat.add_right_cancel eq)).symm ▸ hy))]
    exact Function.update_self ..
  intro z hz
  rw [t.away _ (fun y hy => hz y (.tail _ hy))]
  exact Function.update_of_ne (hz _ (.head _)) _ _

private theorem count_cons (W : Mask V) (x : V) (L : List V) :
    ((x::L).filter W).length = (W x).toNat+(L.filter W).length := by
  cases hx : W x <;> simp [hx,Nat.add_comm]

variable [DecidableEq V]

private theorem insertScan (L : List V) (hk : Function.Injective key)
    (hkey : ∀ x, key x < R) (hm : Marks M key X h i)
    (hr : Block.HoldsList i (words key (diag L)) M)
    (hg : g+R ≤ i) (sep : h+R ≤ g ∨ g+R ≤ h)
    (he : i+2*L.length = e) (hw : Fits w e) (hc : Fits w (c+L.length)) :
    let W := cup (single v) X
    let n := (L.filter W).length
    ∃ N a' b' r', Patched M N key W g L ∧
      Run w 0 ⟨M,i,e,h,g,j,key v,c,a,b,r,1⟩ 19
        ⟨N,e,e,h,g,j,key v,c+n,a',b',r',1⟩ (12*L.length+2*n+1) := by
  induction L generalizing i c M a b r with
  | nil =>
    have : i = e := by simpa using he
    subst i
    exact ⟨M,a,b,r,⟨by simp,fun _ _ => rfl⟩,test (.eq 2 3) 19 rfl rfl (.refl _)⟩
  | cons x L ih =>
    let W := cup (single v) X
    let s := (W x).toNat
    let T := Function.update M (key x+g) s
    rw [List.length_cons] at he hc
    obtain ⟨hu,_,ht⟩ := (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have hx := hkey x
    have hs : s ≤ 1 := by unfold s; cases W x <;> decide
    have hm' : Marks T key X h (i+2) := by
      refine ⟨fun z => (hm.below z).trans_le (by omega),fun z => ?_⟩
      have hz := hkey z
      exact (Function.update_of_ne (by omega : key z+h ≠ key x+g) s M).trans (hm.read z)
    have ht' := ht.frame (mem' := T) fun z hz _ => Function.update_of_ne (by omega) _ _
    have read := fetch (a := a) (b := b) (r := r) (g := g) (j := j) (p := key v)
      (c := c) (m := 1) (by omega) hw hu (hm.below x) _ (hm.read x)
    have compare := pivot (w := w) (M := M) (i := i+2) (e := e) (h := h) (g := g)
      (j := j) (p := key v) (u := key x) (c := c) (b := key x+h) (X x)
    rw [show (decide (key x=key v) || X x) = W x by simp [W,cup,single,hk.eq_iff]] at compare
    have step := (read.trans compare).trans (mark (W x) (hw.of_le (by omega))
      (hc.of_le (by omega)))
    obtain ⟨N,a',b',r',hout,go⟩ := ih (c := c+s) (a := key x) (b := key x+g) (r := s)
      hm' ht' (by omega) (by omega) (hc.of_le (by omega))
    refine ⟨N,a',b',r',hout.cons hk,?_⟩
    rw [count_cons,List.length_cons,← Nat.add_assoc c]
    rw [show 12*(L.length+1)+2*((W x).toNat+(L.filter W).length)+1 =
        (6+3+(3+2*(W x).toNat))+(12*L.length+2*(L.filter W).length+1) by omega]
    exact step.trans go

private theorem justOne (M : Mem) (g x : ℕ) : Writes M g [x] (Function.update M g x) := by
  constructor
  · rw [Block.holdsList_cons_iff]
    exact ⟨Function.update_self ..,Block.holdsList_nil _ _⟩
  intro z hz
  change z < g ∨ g+1 ≤ z at hz
  exact Function.update_of_ne (by omega) _ _

omit [DecidableEq V] in
private theorem listScan (L : List V) (hm : Marks M key X h i)
    (hr : Block.HoldsList i (words key (diag L)) M)
    (he : i+2*L.length = e) (hg : e ≤ g) (hw : Fits w (g+L.length)) :
    let A := (L.filter X).map key
    ∃ N a' b' r', Writes M g A N ∧
      Run w 0 ⟨M,i,e,h,g,0,0,0,a,b,r,0⟩ 19
        ⟨N,e,e,h,g+A.length,0,0,0,a',b',r',0⟩ (8*L.length+3*A.length+1) := by
  induction L generalizing i g M a b r with
  | nil =>
    have : i = e := by simpa using he
    subst i
    exact ⟨M,a,b,r,⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩,
      test (.eq 2 3) 19 rfl rfl (.refl _)⟩
  | cons x L ih =>
    rw [List.length_cons] at he hw
    obtain ⟨hu,_,ht⟩ := (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have read := fetch (a := a) (b := b) (r := r) (g := g) (j := 0) (p := 0)
      (c := 0) (m := 0) (e := e) (by omega) (hw.of_le (by omega)) hu (hm.below x) _ (hm.read x)
    have step := read.trans (emit (X x) (hw.of_le (by omega)))
    dsimp only
    cases hx : X x with
    | false =>
      simp only [hx,Bool.false_eq_true,if_false,Bool.toNat_false,Nat.add_zero] at step
      have hm' : Marks M key X h (i+2) :=
        ⟨fun z => (hm.below z).trans_le (by omega),hm.read⟩
      obtain ⟨N,a',b',r',hout,go⟩ := ih (g := g) (a := key x) (b := key x+h) (r := 0)
        hm' ht (by omega) hg (hw.of_le (by omega))
      rw [List.filter_cons_of_neg (by simp [hx] : ¬ X x),List.length_cons]
      refine ⟨N,a',b',r',hout,?_⟩
      rw [show 8*(L.length+1)+3*((L.filter X).map key).length+1 =
          8+(8*L.length+3*((L.filter X).map key).length+1) by omega]
      exact step.trans go
    | true =>
      simp only [hx,if_true,Bool.toNat_true] at step
      have out := justOne M g (key x)
      have hm' := hm.frame (by omega) out (show i ≤ i+2 by omega)
      have ht' := ht.frame (mem' := Function.update M g (key x)) fun z _ hz =>
        out.away z (.inl (by simp only [Induce.length_words,List.length_map] at hz; omega))
      obtain ⟨N,a',b',r',hout,go⟩ := ih (g := g+1) (a := key x) (b := key x+h) (r := 1)
        hm' ht' (by omega) (by omega) (hw.of_le (by omega))
      rw [List.filter_cons_of_pos hx,List.map_cons,List.length_cons,List.length_cons]
      refine ⟨N,a',b',r',out.append hout,?_⟩
      rw [show g+(((L.filter X).map key).length+1) = g+1+((L.filter X).map key).length by omega,
        show 8*(L.length+1)+3*(((L.filter X).map key).length+1)+1 =
          11+(8*L.length+3*((L.filter X).map key).length+1) by omega]
      exact step.trans go

def insertEntry (M : Mem) (d : Indexed.Data V) (i h g j p : ℕ) : Bank :=
  ⟨M,i,i+2*d.vs.length,h,g,j,p,0,0,0,0,1⟩

def listEntry (M : Mem) (d : Indexed.Data V) (i h p : ℕ) : Bank :=
  ⟨M,i,i+2*d.vs.length,h,p,0,0,0,0,0,0,0⟩

def enlarged (d : Indexed.Data V) (X : Mask V) (v : V) :=
  (d.materialize (cup (single v) X)).val

def size (d : Indexed.Data V) (X : Mask V) (v : V) := (d.card (enlarged d X v)).val

def insertTime (d : Indexed.Data V) (X : Mask V) (v : V) :=
  12*d.vs.length+2*size d X v+4

/-- The trace reaches the final mode test with the actual cardinality
in register 8. A count at most the budget returns the bit one. -/
structure Prepared (w : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (X : Mask V) (v : V) (i h g j : ℕ) : Prop where
  input : Marks N key X h i
  output : Marks N key (enlarged d X v) g i
  untouched : ∀ z, (∀ u, z ≠ key u+g) → N z = M z
  trace : ∃ a b r, Run w 0 (insertEntry M d i h g j (key v)) 19
    ⟨N,i+2*d.vs.length,i+2*d.vs.length,h,g,j,key v,size d X v,a,b,r,1⟩
    (12*d.vs.length+2*size d X v+1)

theorem setup (v : V) (j : ℕ) (hd : d.Valid) (hk : Function.Injective key)
    (hkey : ∀ x, key x < R) (hm : Marks M key X h i)
    (hr : Block.HoldsList i (vertices key d) M)
    (hg : g+R ≤ i) (sep : h+R ≤ g ∨ g+R ≤ h) (hw : Fits w (i+2*d.vs.length)) :
    ∃ N, Prepared w M N key d X v i h g j := by
  obtain ⟨N,a,b,r,hout,go⟩ := insertScan (v := v) (j := j) (a := 0) (b := 0)
    (r := 0) (c := 0) d.vs hk hkey hm hr hg sep rfl hw (hw.of_le (by omega))
  refine ⟨N,⟨hm.below,?_⟩,⟨fun z => by have := hkey z; omega,?_⟩,
    fun z hz => hout.away z (fun x _ => hz x),a,b,r,?_⟩
  · intro z
    rw [hout.away,hm.read]
    intro u _
    have := hkey z
    have := hkey u
    omega
  · intro z
    rw [enlarged,hd.materialize]
    exact hout.at_key z (hd.verts.all z)
  simp only [size,enlarged,hd.materialize,Indexed.Data.val_card]
  rw [Nat.zero_add] at go
  exact go

theorem Prepared.halt (s : Prepared w M N key d X v i h g j) :
    run w program (insertTime d X v) ⟨0,(insertEntry M d i h g j (key v)).data⟩ =
      some ((if size d X v ≤ j then 1 else 0),insertTime d X v) := by
  obtain ⟨a,b,r,go⟩ := s.trace
  let y : Bank := ⟨N,i+2*d.vs.length,i+2*d.vs.length,h,g,j,key v,size d X v,a,b,r,1⟩
  by_cases hc : size d X v ≤ j
  · rw [if_pos hc]
    have finish : Run w 19 y 21 y 2 := by
      refine skip (.eq 12 0) 23 rfl (by decide : (1:ℕ) ≠ 0) ?_
      exact skip (.lt 6 8) 22 rfl (Nat.not_lt.mpr hc) (.refl _)
    have hx : step w program ⟨21,y.data⟩ = .halt 1 :=
      step_halt (s := ⟨21,y.data⟩) (i := 1) rfl
    exact (Executes.of_runs (go.trans finish) (Executes.halt hx)).run_eq
  rw [if_neg hc]
  have finish : Run w 19 y 22 y 2 := by
    refine skip (.eq 12 0) 23 rfl (by decide : (1:ℕ) ≠ 0) ?_
    exact test (.lt 6 8) 22 rfl (Nat.lt_of_not_ge hc) (.refl _)
  have hx : step w program ⟨22,y.data⟩ = .halt 0 :=
    step_halt (s := ⟨22,y.data⟩) (i := 0) rfl
  exact (Executes.of_runs (go.trans finish) (Executes.halt hx)).run_eq

theorem Prepared.frame (s : Prepared w M N key d X v i h g j) (hk : ∀ x, key x < R)
    (z : ℕ) (hz : z < g ∨ g+R ≤ z) : N z = M z :=
  s.untouched z (fun x => by have := hk x; omega)

theorem Prepared.fits (s : Prepared w M N key d X v i h g j)
    (hm : ∀ z, Fits w (M z)) (ho : Fits w 1) : ∀ z, Fits w (N z) := by
  intro z
  by_cases he : ∃ x, z = key x+g
  · obtain ⟨x,rfl⟩ := he
    rw [s.output.read]
    exact ho.of_le (by cases enlarged d X v x <;> decide)
  rw [s.untouched _ (not_exists.mp he)]
  exact hm _

omit [DecidableEq V] in
theorem insert_bounded (hm : ∀ z, Fits w (M z)) (ho : Fits w 1)
    (hh : h ≤ i) (hg : g ≤ i) (hp : p ≤ i) (hj : Fits w j)
    (hw : Fits w (i+2*d.vs.length))
    {z : State 13} (hr : Runs w program ⟨0,(insertEntry M d i h g j p).data⟩ z t) :
    z.data.Bounded w := by
  apply hr.bounded
  refine ⟨?_,hm⟩
  intro a
  fin_cases a <;> first | exact ho | exact fits_zero w | exact hw | exact hj | skip
  all_goals apply hw.of_le
  all_goals simp [insertEntry,Bank.data] <;> omega

/-- Read the output at the inherited keys. -/
def stored (N : Mem) (key : V → ℕ) (g : ℕ) : Mask V := fun x => decide (N (key x+g) = 1)

theorem Prepared.stored_eq (s : Prepared w M N key d X v i h g j) :
    stored N key g = enlarged d X v := by
  funext x
  unfold stored
  rw [s.output.read]
  cases enlarged d X v x <;> rfl

variable (f : Indexed.Data V → Mask V → ℕ → Code (Option (Mask V)))

/-- The remaining indexed computation after the concrete budget test. -/
def resume (d : Indexed.Data V) (W : Mask V) (j flag : ℕ) : Code (Option (Mask V)) :=
  if flag = 1 then pure (some W) else d.compressKnown f W j

theorem Prepared.restoreOne (s : Prepared w M N key d X v i h g j) :
    ∃ flag, run w program (insertTime d X v) ⟨0,(insertEntry M d i h g j (key v)).data⟩ =
        some (flag,insertTime d X v) ∧
      (d.restoreOne f j v X).val = (resume f d (stored N key g) j flag).val ∧
      (d.restoreOne f j v X).time =
        4*d.vs.length+4+(resume f d (stored N key g) j flag).time ∧
      insertTime d X v ≤ 4*(4*d.vs.length+4) := by
  refine ⟨_,s.halt,?_⟩
  rw [s.stored_eq]
  have hc : size d X v ≤ d.vs.length := by
    rw [size,Indexed.Data.val_card]
    exact List.length_filter_le _ _
  have hr : resume f d (enlarged d X v) j (if size d X v ≤ j then 1 else 0) =
      (if size d X v ≤ j then pure (some (enlarged d X v))
       else d.compressKnown f (enlarged d X v) j) := by
    by_cases hh : size d X v ≤ j <;> simp [hh,resume]
  rw [hr]
  refine ⟨rfl,?_,by unfold insertTime; omega⟩
  simp only [Indexed.Data.restoreOne,Code.time_bind,
    Indexed.Data.time_materialize,Indexed.Data.time_card]
  have he (z : ℕ) : 2*d.vs.length+1+(2*d.vs.length+1+z+1)+1 =
      4*d.vs.length+4+z := by omega
  exact he _

def keys (key : V → ℕ) (d : Indexed.Data V) (X : Mask V) := (d.list X).val.map key

def listTime (d : Indexed.Data V) (X : Mask V) := 8*d.vs.length+3*(d.list X).val.length+3

structure Extracted (w : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (X : Mask V) (i h p : ℕ) : Prop where
  written : Writes M p (keys key d X) N
  input : Marks N key X h i
  trace : ∃ a b r, Run w 0 (listEntry M d i h p) 23
    ⟨N,i+2*d.vs.length,i+2*d.vs.length,h,p+(keys key d X).length,0,0,0,a,b,r,0⟩
    (8*d.vs.length+3*(d.list X).val.length+2)

omit [DecidableEq V] in
theorem extract (hm : Marks M key X h i) (hr : Block.HoldsList i (vertices key d) M)
    (hp : i+2*d.vs.length ≤ p) (hw : Fits w (p+d.vs.length)) :
    ∃ N, Extracted w M N key d X i h p := by
  obtain ⟨N,a,b,r,out,go⟩ := listScan (a := 0) (b := 0) (r := 0) d.vs hm hr rfl hp hw
  let e := i+2*d.vs.length
  let y : Bank := ⟨N,e,e,h,p+(keys key d X).length,0,0,0,a,b,r,0⟩
  have finish : Run w 19 y 23 y 1 := test (.eq 12 0) 23 rfl rfl (.refl _)
  have wr : Writes M p (keys key d X) N := by rw [keys,Indexed.Data.val_list]; exact out
  refine ⟨N,wr,hm.frame (by omega) wr le_rfl,a,b,r,?_⟩
  rw [← Indexed.Data.val_list d X] at go
  rw [show (d.list X).val.length = (keys key d X).length by simp only [keys,List.length_map]]
  exact go.trans finish

omit [DecidableEq V] in
theorem Extracted.halt (s : Extracted w M N key d X i h p) :
    run w program (listTime d X) ⟨0,(listEntry M d i h p).data⟩ =
      some (p+(keys key d X).length,listTime d X) := by
  obtain ⟨a,b,r,go⟩ := s.trace
  let e := i+2*d.vs.length
  let y : Bank := ⟨N,e,e,h,p+(keys key d X).length,0,0,0,a,b,r,0⟩
  have hx : step w program ⟨23,y.data⟩ = .halt (p+(keys key d X).length) :=
    step_halt (s := ⟨23,y.data⟩) (i := 5) rfl
  exact (Executes.of_runs go (Executes.halt hx)).run_eq

omit [DecidableEq V] in
theorem list_bounded (hm : ∀ z, Fits w (M z)) (ho : Fits w 1)
    (hh : Fits w h) (hp : i+2*d.vs.length ≤ p) (hw : Fits w (p+d.vs.length))
    {z : State 13} (hr : Runs w program ⟨0,(listEntry M d i h p).data⟩ z t) :
    z.data.Bounded w := by
  apply hr.bounded
  refine ⟨?_,hm⟩
  intro a
  fin_cases a <;> first | exact ho | exact fits_zero w | exact hh | skip
  all_goals apply hw.of_le
  all_goals simp [listEntry,Bank.data] <;> omega

omit [DecidableEq V] in
theorem Extracted.fits (s : Extracted w M N key d X i h p)
    (hm : ∀ z, Fits w (M z)) (ho : Fits w 1)
    (hh : Fits w h) (hp : i+2*d.vs.length ≤ p) (hw : Fits w (p+d.vs.length)) :
    ∀ z, Fits w (N z) := by
  obtain ⟨_,_,_,go⟩ := s.trace
  exact (list_bounded hm ho hh hp hw go).2

theorem Extracted.restore (s : Extracted w M N key d X i h p) (k : ℕ) :
    ∃ L, Writes M p (L.map key) N ∧
      run w program (listTime d X) ⟨0,(listEntry M d i h p).data⟩ =
        some (p+L.length,listTime d X) ∧
      (d.restore f X k).val = (d.tryBudgets f L k).val ∧
      (d.restore f X k).time = (d.list X).time+(d.tryBudgets f L k).time+1 ∧
      listTime d X ≤ 6*(d.list X).time := by
  refine ⟨(d.list X).val,s.written,?_,rfl,rfl,?_⟩
  · simpa only [keys,List.length_map] using s.halt
  rw [listTime,Indexed.Data.time_list,Indexed.Data.val_list]
  have := List.length_filter_le X d.vs
  omega

end DFVS.Flat.Reinsert
