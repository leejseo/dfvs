import SccBase

/-!
# Building both adjacency tables in one memory

The first pass clears the two heads at each live key. The second pass
reads each input arc once and prepends a cell to each orientation. All
pointers are absolute word addresses and zero is the empty list.
-/

namespace DFVS.Flat.SccRows
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words Keep WritesIn GraphAt)
open SccBase (Row tables)

/-- Registers 2,3,4 are the common cursor and the vertex and arc limits.
Registers 5,6 are head bases and 7,8 the next free cells. Registers 9,10
hold the input keys and 11,12 the address and old value of a head. -/
def program : Program .standard 13 := [
  .branch (.eq 2 3) 9,
  .op (.load 9 2), .op (.bin .add 11 5 9), .op (.store 11 0),
  .op (.bin .add 11 6 9), .op (.store 11 0),
  .op (.bin .add 2 2 1), .op (.bin .add 2 2 1), .jump 0,
  -- 9. Read the endpoints of the next arc.
  .branch (.eq 2 4) 29,
  .op (.load 9 2), .op (.bin .add 2 2 1),
  .op (.load 10 2), .op (.bin .add 2 2 1),
  -- 14. Link the new forward cell.
  .op (.bin .add 11 5 9), .op (.load 12 11), .op (.store 11 7),
  .op (.store 7 10), .op (.bin .add 7 7 1),
  .op (.store 7 12), .op (.bin .add 7 7 1),
  -- 21. Link the new reverse cell.
  .op (.bin .add 11 6 10), .op (.load 12 11), .op (.store 11 8),
  .op (.store 8 9), .op (.bin .add 8 8 1),
  .op (.store 8 12), .op (.bin .add 8 8 1),
  .jump 9, .halt 1]

theorem fixed : program.length = 30 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  z : ℕ
  b : ℕ
  c : ℕ
  f : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  a : ℕ
  x : ℕ

def Bank.data (s : Bank) : Data 13 :=
  ⟨![0,1,s.i,s.e,s.z,s.b,s.c,s.f,s.r,s.u,s.v,s.a,s.x],s.mem⟩

private def Bank.put (s : Bank) (l : Fin 13) (x : ℕ) : Bank :=
  match l.val with
  | 2 => {s with i := x}
  | 7 => {s with f := x}
  | 8 => {s with r := x}
  | 9 => {s with u := x}
  | 10 => {s with v := x}
  | 11 => {s with a := x}
  | 12 => {s with x := x}
  | _ => s

private theorem Bank.set (s : Bank) (l : Fin 13) (x : ℕ) (hl : l.val = 2 ∨ 7 ≤ l.val) :
    s.data.set l x = (s.put l x).data := by
  apply Data.ext
  · funext j
    fin_cases l <;> first | (exfalso; exact (by decide : ¬ _) hl) | (fin_cases j <;> rfl)
  · fin_cases l <;> rfl

abbrev Run (w pc : ℕ) (x : Bank) (pc' : ℕ) (y : Bank) (steps : ℕ) :=
  Runs w program ⟨pc,x.data⟩ ⟨pc',y.data⟩ steps

section Steps
variable {w pc pc' t : ℕ} {x y : Bank}

private theorem skip (c : Cond 13) (j : ℕ) (hp : program[pc]? = some (.branch c j))
    (hc : ¬c.Holds x.data) (r : Run w (pc+1) x pc' y t) : Run w pc x pc' y (t+1) := by
  refine r.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) hp,if_neg hc]

private theorem test (c : Cond 13) (hp : program[pc]? = some (.branch c pc'))
    (hc : c.Holds x.data) : Run w pc x pc' x 1 := by
  refine .single ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) hp,if_pos hc]

private theorem load (a b : Fin 13) (v : ℕ) (hp : program[pc]? = some (.op (.load a b)))
    (ha : a.val = 2 ∨ 7 ≤ a.val) (hv : x.mem (x.data.regs b) = v)
    (r : Run w (pc+1) (x.put a v) pc' y t) : Run w pc x pc' y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_load,Bank.set _ _ _ ha,← hv]
  rfl

private theorem plus (a b c : Fin 13) (v : ℕ) (hp : program[pc]? = some (.op (.bin .add a b c)))
    (ha : a.val = 2 ∨ 7 ≤ a.val) (hv : x.data.regs b+x.data.regs c = v) (hw : Fits w v)
    (r : Run w (pc+1) (x.put a v) pc' y t) : Run w pc x pc' y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_bin,BinOp.eval,hv,Data.put_of_fits hw,Bank.set _ _ _ ha]

private theorem save (a b : Fin 13) (i v : ℕ) (hp : program[pc]? = some (.op (.store a b)))
    (hi : x.data.regs a = i) (hv : x.data.regs b = v)
    (r : Run w (pc+1) {x with mem := Function.update x.mem i v} pc' y t) :
    Run w pc x pc' y (t+1) := by
  subst i v
  exact r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp rfl)

end Steps

variable {M N : Mem} {w q i b c e z f r u v a x p h l : ℕ}
  {V : Type} {key : V → ℕ} {d : Indexed.Data V}

def clearAt (M : Mem) (b c u : ℕ) : Mem :=
  Function.update (Function.update M (b+u) 0) (c+u) 0

def push (M : Mem) (h p x : ℕ) : Mem :=
  Function.update (Function.update (Function.update M h p) p x) (p+1) (M h)

private theorem vertex {k : ℕ} (hi : i+2 ≤ e) (he : Fits w e)
    (hk : M i = k) (hb : Fits w (b+k)) (hc : Fits w (c+k)) :
    Run w 0 ⟨M,i,e,z,b,c,f,r,u,v,a,x⟩ 0
      ⟨clearAt M b c k,i+2,e,z,b,c,f,r,k,v,c+k,x⟩ 9 := by
  refine skip (.eq 2 3) 9 rfl (show i ≠ e by omega) ?_
  refine load 9 2 k rfl (by decide) hk ?_
  refine plus 11 5 9 (b+k) rfl (by decide) rfl hb ?_
  refine save 11 0 (b+k) 0 rfl rfl rfl ?_
  refine plus 11 6 9 (c+k) rfl (by decide) rfl hc ?_
  refine save 11 0 (c+k) 0 rfl rfl rfl ?_
  refine plus 2 2 1 (i+1) rfl (by decide) rfl (he.of_le (by omega)) ?_
  refine plus 2 2 1 (i+2) rfl (by decide) rfl (he.of_le hi) ?_
  exact .single (step_jump (t := 0) rfl)

private theorem pair {k m : ℕ} (hi : i+2 ≤ z) (he : Fits w z)
    (hk : M i = k) (hm : M (i+1) = m) :
    Run w 9 ⟨M,i,e,z,b,c,f,r,u,v,a,x⟩ 14 ⟨M,i+2,e,z,b,c,f,r,k,m,a,x⟩ 5 := by
  refine skip (.eq 2 4) 29 rfl (show i ≠ z by omega) ?_
  refine load 9 2 k rfl (by decide) hk ?_
  refine plus 2 2 1 (i+1) rfl (by decide) rfl (he.of_le (by omega)) ?_
  refine load 10 2 m rfl (by decide) hm ?_
  exact plus 2 2 1 (i+2) rfl (by decide) rfl (he.of_le hi) (.refl _)

private theorem linkF (hu : Fits w (b+u)) (hf : Fits w (f+2)) :
    Run w 14 ⟨M,i,e,z,b,c,f,r,u,v,a,x⟩ 21
      ⟨push M (b+u) f v,i,e,z,b,c,f+2,r,u,v,b+u,M (b+u)⟩ 7 := by
  refine plus 11 5 9 (b+u) rfl (by decide) rfl hu ?_
  refine load 12 11 (M (b+u)) rfl (by decide) rfl ?_
  refine save 11 7 (b+u) f rfl rfl rfl ?_
  refine save 7 10 f v rfl rfl rfl ?_
  refine plus 7 7 1 (f+1) rfl (by decide) rfl (hf.of_le (by omega)) ?_
  refine save 7 12 (f+1) (M (b+u)) rfl rfl rfl ?_
  exact plus 7 7 1 (f+2) rfl (by decide) rfl hf (.refl _)

private theorem linkR (hv : Fits w (c+v)) (hr : Fits w (r+2)) :
    Run w 21 ⟨M,i,e,z,b,c,f,r,u,v,a,x⟩ 9
      ⟨push M (c+v) r u,i,e,z,b,c,f,r+2,u,v,c+v,M (c+v)⟩ 8 := by
  refine plus 11 6 10 (c+v) rfl (by decide) rfl hv ?_
  refine load 12 11 (M (c+v)) rfl (by decide) rfl ?_
  refine save 11 8 (c+v) r rfl rfl rfl ?_
  refine save 8 9 r u rfl rfl rfl ?_
  refine plus 8 8 1 (r+1) rfl (by decide) rfl (hr.of_le (by omega)) ?_
  refine save 8 12 (r+1) (M (c+v)) rfl rfl rfl ?_
  refine plus 8 8 1 (r+2) rfl (by decide) rfl hr ?_
  exact .single (step_jump (t := 9) rfl)


/-! ## Prepending one cell in either orientation -/

private theorem moveRow {xs : List V} {L H : ℕ}
    (ht : Row M key l h p xs) (hL : L ≤ l) (hH : h ≤ H) (fr : Keep M N l h) :
    Row N key L H p xs := by
  induction xs generalizing p with
  | nil => exact ht
  | cons x xs ih =>
    rw [Row] at ht ⊢
    obtain ⟨lo,hi,val,tail⟩ := ht
    rw [fr p lo (by omega),fr (p+1) (by omega) (by omega)]
    exact ⟨hL.trans lo,hi.trans hH,val,ih tail⟩

private theorem away (h1 : z ≠ h) (h2 : z < p ∨ p+2 ≤ z) :
    push M h p x z = M z := by
  rw [push,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
    Function.update_of_ne h1]

private theorem pushFrame (hb : b ≤ h) (hp : h < p) (he : p+2 ≤ e) :
    WritesIn M (push M h p x) b e :=
  fun _ hz => away (by omega) (by omega)

variable [DecidableEq V]

private theorem extend (hn : Keys.Names key q) (hb : b+q ≤ l) (hl : l ≤ p)
    {A : V → List V} (rows : ∀ y, Row M key l p (M (b+key y)) (A y)) (s t : V) :
    let T := push M (b+key s) p (key t)
    ∀ y, Row T key l (p+2) (T (b+key y))
      (Function.update A s (t :: A s) y) := by
  let T := push M (b+key s) p (key t)
  have hs := hn.lt s
  have old (y : V) : Row T key l (p+2) (M (b+key y)) (A y) :=
    moveRow (rows y) le_rfl (by omega) (fun _ lo hi => away (by omega) (.inl hi))
  intro U y
  by_cases he : y = s
  · subst y
    have hh : U (b+key s) = p := by
      unfold U push
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_self]
    have hx : U p = key t := by
      unfold U push
      rw [Function.update_of_ne (by omega),Function.update_self]
    have ht : U (p+1) = M (b+key s) := Function.update_self ..
    rw [Function.update_self,Row,hh,hx,ht]
    exact ⟨hl,le_rfl,rfl,old s⟩
  · have hne : key y ≠ key s := fun e => he (hn.inj e)
    have hy := hn.lt y
    have hh : U (b+key y) = M (b+key y) := away (by omega) (by omega)
    rw [Function.update_of_ne he,hh]
    exact old y

/-- In each pool the occupied interval ends at the current free cursor.
This excludes every link into either pool's unused suffix. -/
structure Rows (M : Mem) (key : V → ℕ) (b q f r : ℕ) (T : RamScc.Tables V) : Prop where
  fwd : ∀ y, Row M key (b+2*q) f (M (b+key y)) (T.fwd y)
  rev : ∀ y, Row M key (b+4*q) r (M (b+q+key y)) (T.rev y)

def add (M : Mem) (b q f r u v : ℕ) :=
  push (push M (b+u) f v) (b+q+v) r u

private theorem emit {T : RamScc.Tables V} (hs : Rows M key b q f r T)
    (hn : Keys.Names key q) (hl : b+2*q ≤ f) (hf : f+2 ≤ b+4*q)
    (hr : b+4*q ≤ r) (he : r+2 ≤ b+6*q) (s t : V) :
    let U := add M b q f r (key s) (key t)
    Rows U key b q (f+2) (r+2) (RamScc.emit T s t) ∧ WritesIn M U b (b+6*q) := by
  let A := push M (b+key s) f (key t)
  let B := push A (b+q+key t) r (key s)
  have sk := hn.lt s
  have tk := hn.lt t
  have F : ∀ y, Row A key (b+2*q) (f+2) (A (b+key y)) ((RamScc.emit T s t).fwd y) :=
    extend hn (by omega) hl hs.fwd s t
  have R : ∀ y, Row A key (b+4*q) r (A (b+q+key y)) (T.rev y) := by
    intro y
    have eq : A (b+q+key y) = M (b+q+key y) := by
      have := hn.lt y
      exact away (by omega) (by omega)
    rw [eq]
    exact moveRow (hs.rev y) le_rfl le_rfl (fun _ lo _ => away (by omega) (by omega))
  refine ⟨⟨?_,extend hn (by omega) hr R t s⟩,
    (pushFrame (M := M) (h := b+key s) (p := f) (x := key t)
      (by omega) (by omega) (by omega)).trans (pushFrame (by omega) (by omega) he)⟩
  intro y
  change Row B key _ _ (B (b+key y)) _
  have eq : B (b+key y) = A (b+key y) := by
    have := hn.lt y
    exact away (by omega) (by omega)
  rw [eq]
  exact moveRow (F y) le_rfl le_rfl (fun _ lo hi => away (by omega) (by omega))


/-! ## Scans over the two parts of the packed input -/

omit [DecidableEq V] in
private theorem clear (vs : List V) (hn : Keys.Names key q) (hi : i+2*vs.length = e)
    (he : e ≤ b) (hw : Fits w (b+6*q))
    (hg : Block.HoldsList i (Induce.words key (Induce.diag vs)) M) :
    ∃ N k m, Run w 0 ⟨M,i,e,z,b,b+q,f,r,u,v,a,x⟩ 9
      ⟨N,e,e,z,b,b+q,f,r,k,v,m,x⟩ (9*vs.length+1) ∧
      WritesIn M N b (b+2*q) ∧ (∀ j, N j = 0 ∨ N j = M j) ∧
      ∀ y ∈ vs, N (b+key y) = 0 ∧ N (b+q+key y) = 0 := by
  induction vs generalizing M i u a with
  | nil =>
    have : i = e := by simpa using hi
    subst i
    exact ⟨M,u,a,test (.eq 2 3) rfl rfl,fun _ _ => rfl,fun _ => .inr rfl,by simp⟩
  | cons y vs ih =>
    rw [List.length_cons,Nat.mul_succ] at hi
    obtain ⟨head,_,tail⟩ :=
      (Block.holdsList_cons_iff.mp hg).imp_right Block.holdsList_cons_iff.mp
    let A := clearAt M b (b+q) (key y)
    have hy := hn.lt y
    have fr : WritesIn M A b (b+2*q) := by
      intro j h
      unfold A clearAt
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    have atY : A (b+key y) = 0 ∧ A (b+q+key y) = 0 := by
      unfold A clearAt
      rw [Function.update_of_ne (by omega),Function.update_self,Function.update_self]
      exact ⟨rfl,rfl⟩
    have go := vertex (z := z) (u := u) (v := v) (f := f) (r := r) (a := a) (x := x)
      (i := i) (b := b) (c := b+q) (show i+2 ≤ e by omega) (hw.of_le (by omega))
      head (hw.of_le (by omega)) (hw.of_le (by omega))
    have saved : Block.HoldsList (i+2) (Induce.words key (Induce.diag vs)) A := by
      refine Block.HoldsList.frame tail (fun j _ hj => fr j (.inl ?_))
      rw [Induce.length_words] at hj
      simp only [Induce.diag,List.length_map] at hj
      omega
    obtain ⟨N,k,m,run,frame,zero,hN⟩ :=
      ih (i := i+2) (u := key y) (a := b+q+key y) (by omega) saved
    refine ⟨N,k,m,?_,fr.trans frame,?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ,show 9*vs.length+9+1 = 9+(9*vs.length+1) by omega]
      exact go.trans run
    · intro j
      rcases zero j with hj|hj
      · exact .inl hj
      rw [hj]
      by_cases h : j = b+key y
      · subst j; exact .inl atY.1
      by_cases h' : j = b+q+key y
      · subst j; exact .inl atY.2
      exact .inr ((Function.update_of_ne h' _ _).trans (Function.update_of_ne h _ _))
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|hs
      · exact ⟨(zero _).elim id (fun h => h.trans atY.1),
          (zero _).elim id (fun h => h.trans atY.2)⟩
      exact hN _ hs


private theorem scan (es : List (V × V)) (hn : Keys.Names key q)
    (hi : i+2*es.length = z) (hz : z ≤ b) (hw : Fits w (b+6*q))
    (hl : b+2*q ≤ f) (hf : f+2*es.length ≤ b+4*q)
    (hr : b+4*q ≤ r) (he : r+2*es.length ≤ b+6*q)
    {T : RamScc.Tables V} (hs : Rows M key b q f r T)
    (hg : Block.HoldsList i (Induce.words key es) M) :
    ∃ N k m g y, Run w 9 ⟨M,i,e,z,b,b+q,f,r,u,v,a,x⟩ 29
      ⟨N,z,e,z,b,b+q,f+2*es.length,r+2*es.length,k,m,g,y⟩ (20*es.length+1) ∧
      WritesIn M N b (b+6*q) ∧ Rows N key b q (f+2*es.length) (r+2*es.length)
        (es.foldl (fun t p => RamScc.emit t p.1 p.2) T) := by
  induction es generalizing M i f r u v a x T with
  | nil =>
    have : i = z := by simpa using hi
    subst i
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.foldl_nil]
    exact ⟨M,u,v,a,x,test (.eq 2 4) rfl rfl,fun _ _ => rfl,hs⟩
  | cons s es ih =>
    rcases s with ⟨s,t⟩
    simp only [List.length_cons,Nat.mul_succ] at hi hf he ⊢
    obtain ⟨head,second,tail⟩ :=
      (Block.holdsList_cons_iff.mp hg).imp_right Block.holdsList_cons_iff.mp
    have sk := hn.lt s
    have tk := hn.lt t
    let A := push M (b+key s) f (key t)
    let B := add M b q f r (key s) (key t)
    have read := pair (e := e) (b := b) (c := b+q) (f := f) (r := r)
      (u := u) (v := v) (a := a) (x := x) (show i+2 ≤ z by omega) (hw.of_le (by omega)) head second
    have go : Run w 9 ⟨M,i,e,z,b,b+q,f,r,u,v,a,x⟩ 9
        ⟨B,i+2,e,z,b,b+q,f+2,r+2,key s,key t,b+q+key t,A (b+q+key t)⟩ 20 := by
      have F := linkF (M := M) (i := i+2) (e := e) (z := z) (b := b) (c := b+q)
        (f := f) (r := r) (u := key s) (v := key t) (a := a) (x := x)
        (hw.of_le (by omega)) (hw.of_le (by omega))
      have R := linkR (M := A) (i := i+2) (e := e) (z := z) (b := b) (c := b+q)
        (f := f+2) (r := r) (u := key s) (v := key t) (a := b+key s) (x := M (b+key s))
        (hw.of_le (by omega)) (hw.of_le (by omega))
      exact (read.trans F).trans R
    obtain ⟨hs',fr⟩ := emit hs hn hl (by omega) hr (by omega) s t
    have saved : Block.HoldsList (i+2) (Induce.words key es) B := by
      refine Block.HoldsList.frame tail (fun j _ hj => fr j (.inl ?_))
      rw [Induce.length_words] at hj
      omega
    obtain ⟨N,k,m,g,y,run,frame,out⟩ := ih (M := B) (i := i+2)
      (u := key s) (v := key t) (a := b+q+key t) (x := A (b+q+key t))
      (by omega) (by omega) (by omega) (by omega) (by omega) hs' saved
    rw [show f+(2*es.length+2) = f+2+2*es.length by omega,
      show r+(2*es.length+2) = r+2+2*es.length by omega,
      show 20*es.length+20+1 = 20+(20*es.length+1) by omega]
    exact ⟨N,k,m,g,y,go.trans run,fr.trans frame,out⟩


/-! ## The full execution -/

def entry (M : Mem) (d : Indexed.Data V) (q b : ℕ) : Bank :=
  let e := 8*q + 2*d.vs.length
  ⟨M,8*q,e,e+2*d.es.length,b,b+q,b+2*q,b+4*q,0,0,0,0⟩

def cost (d : Indexed.Data V) := 9*d.vs.length+20*d.es.length+3

omit [DecidableEq V] in
theorem cost_le (d : Indexed.Data V) : cost d ≤ 64*d.vol := by
  unfold cost Indexed.Data.vol
  omega

omit [DecidableEq V] in
theorem bounded {y : State 13} {t : ℕ} (hv : d.vol ≤ q) (hm : Words w M)
    (hf : Fits w (b+6*q)) (hlo : 14*q ≤ b)
    (run : Runs w program ⟨0,(entry M d q b).data⟩ y t) :
    y.data.Bounded w := by
  apply run.bounded
  refine ⟨?_,hm⟩
  unfold Indexed.Data.vol at hv
  intro j
  fin_cases j <;> apply hf.of_le <;> simp [entry,Bank.data] <;> omega

/-- The heads are valid pointers in the entire reserved region.
The field `pools` gives the sharper bounds inside each occupied prefix. -/
structure Built (w q b : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) : Prop where
  pos : 0 < b
  frame : WritesIn M N b (b+6*q)
  words : Words w N
  forward : ∀ u, Row N key b (b+6*q) (N (b+key u)) ((tables d).fwd u)
  reverse : ∀ u, Row N key b (b+6*q) (N (b+q+key u)) ((tables d).rev u)
  pools : Rows N key b q (b+2*q+2*d.es.length) (b+4*q+2*d.es.length) (tables d)
  trace : ∃ y, Run w 0 (entry M d q b) 29 y (9*d.vs.length+20*d.es.length+2) ∧
    y.mem = N ∧ y.f = b+2*q+2*d.es.length ∧ y.r = b+4*q+2*d.es.length
  halt : run w program (cost d) ⟨0,(entry M d q b).data⟩ = some (1,cost d)

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words w M) (hb : 0 < b) (hf : Fits w (b+6*q)) (hlo : 14*q ≤ b)
    (hg : GraphAt M key d (8*q)) :
    ∃ N, Built w q b M N key d := by
  let e := 8*q+2*d.vs.length
  let z := e+2*d.es.length
  have vol := hv
  unfold Indexed.Data.vol at vol
  have hz : z ≤ b := by unfold z e; omega
  have he : e ≤ b := by unfold e; omega
  obtain ⟨A,s,t,start,fr,_,heads⟩ := clear (z := z) (f := b+2*q) (r := b+4*q)
    (u := 0) (v := 0) (a := 0) (x := 0) d.vs hn (i := 8*q) (e := e)
    rfl he hf hg.diagonal
  have init : Rows A key b q (b+2*q) (b+4*q) (RamScc.empty V) :=
    ⟨fun u => (heads u (hd.verts.all u)).1,fun u => (heads u (hd.verts.all u)).2⟩
  have arcs : Block.HoldsList e (Induce.words key d.es) A := by
    have h := (Block.holdsList_append_iff.mp hg).2
    rw [Induce.length_vertices] at h
    refine Block.HoldsList.frame h (fun j _ hj => fr j (.inl ?_))
    rw [Induce.length_words] at hj
    unfold z e at hz
    omega
  obtain ⟨N,k,m,g,y,go,frame,out⟩ := scan (e := e) (z := z) (u := s)
    (v := 0) (a := t) (x := 0) d.es hn (i := e) rfl hz hf
    le_rfl (by omega) le_rfl (by omega) init arcs
  let exit : Bank := ⟨N,z,e,z,b,b+q,b+2*q+2*d.es.length,b+4*q+2*d.es.length,k,m,g,y⟩
  have all : Run w 0 (entry M d q b) 29 exit (9*d.vs.length+20*d.es.length+2) := by
    rw [show 9*d.vs.length+20*d.es.length+2 =
        (9*d.vs.length+1)+(20*d.es.length+1) by omega]
    exact start.trans go
  have stop : step w program ⟨29,exit.data⟩ = .halt 1 :=
    step_halt (s := ⟨29,exit.data⟩) (i := 1) rfl
  refine ⟨N,⟨hb,(fr.widen le_rfl (by omega)).trans frame,
    (bounded hv hm hf hlo all).2,?_,?_,out,⟨exit,all,rfl,rfl,rfl⟩,
    (Executes.of_runs all (Executes.halt stop)).run_eq⟩⟩
  · intro u
    exact moveRow (out.fwd u) (by omega) (by omega) (Keep.refl _ _ _)
  · intro u
    exact moveRow (out.rev u) (by omega) (by omega) (Keep.refl _ _ _)

end DFVS.Flat.SccRows
