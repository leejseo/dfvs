import DFVS.RamInduce
import DFVS.RamRecBase
import Mathlib.Tactic.FinCases
import CslibFrontier.Computability.WordRAM.ListArray

/-!
# Stable restriction of the two record arrays on a fixed Word RAM

Each vertex occupies a diagonal pair. Arc pairs follow the vertex pairs.
Both fields of every record are keys into a mark array. Changing the base
of this array selects a different mask without changing any records.
The two passes share one loop and append to a fresh area of memory.
-/
namespace DFVS.Flat.Induce
open Cslib.WordRAM

/-- Registers 0 and 1 are constants. Registers 2 through 7 hold input
cursor, current stop, final stop, output cursor, phase and output split.
Registers 8 to 10 are temporaries. Register 11 is the mark-array base. -/
def program : Program .standard 12 := [
  .branch (.eq 2 3) 16,
  .op (.load 8 2), .op (.bin .add 2 2 1),
  .op (.load 9 2), .op (.bin .add 2 2 1),
  .op (.bin .add 10 8 11), .op (.load 10 10), .branch (.eq 10 0) 0,
  .op (.bin .add 10 9 11), .op (.load 10 10), .branch (.eq 10 0) 0,
  .op (.store 5 8), .op (.bin .add 5 5 1),
  .op (.store 5 9), .op (.bin .add 5 5 1), .jump 0,
  .branch (.eq 6 1) 21,
  .op (.copy 7 5), .op (.copy 3 4), .op (.copy 6 1), .jump 0,
  .halt 5]

theorem fixed : program.length = 22 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

abbrev Mem := ℕ → ℕ

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  f : ℕ
  j : ℕ
  phase : ℕ
  mid : ℕ
  x : ℕ
  y : ℕ
  t : ℕ
  h : ℕ

def Bank.data (b : Bank) : Data 12 :=
  ⟨![0,1,b.i,b.e,b.f,b.j,b.phase,b.mid,b.x,b.y,b.t,b.h],b.mem⟩

private def Bank.put (b : Bank) (r : Fin 12) (v : ℕ) :=
  match r.val with
  | 2 => {b with i := v}
  | 3 => {b with e := v}
  | 5 => {b with j := v}
  | 6 => {b with phase := v}
  | 7 => {b with mid := v}
  | 8 => {b with x := v}
  | 9 => {b with y := v}
  | 10 => {b with t := v}
  | _ => b

private theorem Bank.set (b : Bank) (r : Fin 12) (v : ℕ)
    (hr : 2 ≤ r.val ∧ r.val ≠ 4 ∧ r.val ≤ 10) :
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

private theorem test (c : Cond 12) (j : ℕ) (hp : program[pc]? = some (.branch c j))
    (hc : c.Holds x.data) (r : Run w j x q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) hp,if_pos hc]

private theorem skip (c : Cond 12) (j : ℕ) (hp : program[pc]? = some (.branch c j))
    (hc : ¬c.Holds x.data) (r : Run w (pc+1) x q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) hp,if_neg hc]

private theorem load (a b : Fin 12) (v : ℕ) (hp : program[pc]? = some (.op (.load a b)))
    (ha : 2 ≤ a.val ∧ a.val ≠ 4 ∧ a.val ≤ 10) (hv : x.mem (x.data.regs b) = v)
    (r : Run w (pc+1) (x.put a v) q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_load, Bank.set _ _ _ ha,← hv]
  rfl

private theorem plus (a b c : Fin 12) (v : ℕ)
    (hp : program[pc]? = some (.op (.bin .add a b c)))
    (ha : 2 ≤ a.val ∧ a.val ≠ 4 ∧ a.val ≤ 10)
    (hv : x.data.regs b + x.data.regs c = v) (hw : Fits w v)
    (r : Run w (pc+1) (x.put a v) q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  change Data.put w x.data a (x.data.regs b + x.data.regs c) = _
  rw [hv,Data.put_of_fits hw, Bank.set _ _ _ ha]

private theorem save (a : Fin 12) (i v : ℕ) (hp : program[pc]? = some (.op (.store 5 a)))
    (hi : x.j = i) (hv : x.data.regs a = v)
    (r : Run w (pc+1) {x with mem := Function.update x.mem i v} q y t) :
    Run w pc x q y (t+1) := by
  subst i v
  exact r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp rfl)

private theorem copy (a b : Fin 12)
    (hp : program[pc]? = some (.op (.copy a b)))
    (ha : 2 ≤ a.val ∧ a.val ≠ 4 ∧ a.val ≤ 10)
    (r : Run w (pc+1) (x.put a (x.data.regs b)) q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_copy,Bank.set _ _ _ ha]

variable {M : Mem} {i e f j p m a b h : ℕ}

def storePair (M : Mem) (j u v : ℕ) := Function.update (Function.update M j u) (j+1) v

private theorem record (u v : ℕ) (hi : i < e) (hw : Fits w (j+2)) (hj : e ≤ j)
    (hu : M i = u) (hv : M (i+1) = v)
    (h₁ : u+h < i) (h₂ : v+h < i) (s z : Bool)
    (hs : M (u+h) = s.toNat) (hz : M (v+h) = z.toNat) :
    ∃ x y r l, l ≤ 16 ∧
      Run w 0 ⟨M,i,e,f,j,p,m,a,b,t,h⟩ 0
        ⟨if s && z then storePair M j u v else M,i+2,e,f,
          if s && z then j+2 else j,p,m,x,y,r,h⟩ l := by
  have go : ∀ (Y : Bank) (L : ℕ),
      Run w 8 ⟨M,i+2,e,f,j,p,m,u,v,s.toNat,h⟩ 0 Y L → s = true →
      Run w 0 ⟨M,i,e,f,j,p,m,a,b,t,h⟩ 0 Y (L+8) := by
    intro Y L rest he
    refine skip (.eq 2 3) 16 rfl hi.ne ?_
    refine load 8 2 u rfl (by decide) hu ?_
    refine plus 2 2 1 (i+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
    refine load 9 2 v rfl (by decide) hv ?_
    refine plus 2 2 1 (i+2) rfl (by decide) rfl (hw.of_le (by omega)) ?_
    refine plus 10 8 11 (u+h) rfl (by decide) rfl (hw.of_le (by omega)) ?_
    refine load 10 10 s.toNat rfl (by decide) hs ?_
    exact skip (.eq 10 0) 0 rfl (show s.toNat ≠ 0 by simp [he]) rest
  cases s with
  | false =>
    refine ⟨u,v,0,8,by decide,?_⟩
    refine skip (.eq 2 3) 16 rfl hi.ne ?_
    refine load 8 2 u rfl (by decide) hu ?_
    refine plus 2 2 1 (i+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
    refine load 9 2 v rfl (by decide) hv ?_
    refine plus 2 2 1 (i+2) rfl (by decide) rfl (hw.of_le (by omega)) ?_
    refine plus 10 8 11 (u+h) rfl (by decide) rfl (hw.of_le (by omega)) ?_
    refine load 10 10 0 rfl (by decide) hs ?_
    exact test (.eq 10 0) 0 rfl rfl (.refl _)
  | true =>
    cases z with
    | false =>
      refine ⟨u,v,0,11,by decide,go _ 3 ?_ rfl⟩
      refine plus 10 9 11 (v+h) rfl (by decide) rfl (hw.of_le (by omega)) ?_
      refine load 10 10 0 rfl (by decide) hz ?_
      exact test (.eq 10 0) 0 rfl rfl (.refl _)
    | true =>
      refine ⟨u,v,1,16,le_rfl,go _ 8 ?_ rfl⟩
      refine plus 10 9 11 (v+h) rfl (by decide) rfl (hw.of_le (by omega)) ?_
      refine load 10 10 1 rfl (by decide) hz ?_
      refine skip (.eq 10 0) 0 rfl (by decide : (1:ℕ) ≠ 0) ?_
      refine save 8 j u rfl rfl rfl ?_
      refine plus 5 5 1 (j+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
      refine save 9 (j+1) v rfl rfl rfl ?_
      refine plus 5 5 1 (j+2) rfl (by decide) rfl hw ?_
      exact jump rfl (.refl _)

/-- The entire modified interval, with equality on all other cells. -/
structure Writes (M : Mem) (j : ℕ) (ys : List ℕ) (N : Mem) : Prop where
  held : Block.HoldsList j ys N
  away : ∀ l, l < j ∨ j+ys.length ≤ l → N l = M l

variable {N P : Mem} {xs ys : List ℕ}

theorem Writes.append (a : Writes M j xs N) (b : Writes N (j+xs.length) ys P) :
    Writes M j (xs ++ ys) P := by
  refine ⟨(a.held.frame (mem' := P) fun l _ hl => b.away _ (.inl hl)).append b.held,?_⟩
  intro l hl
  rw [List.length_append] at hl
  exact (b.away _ (by omega)).trans (a.away _ (by omega))

private theorem blank : Writes M j [] M := ⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩

private theorem pair (u v : ℕ) : Writes M j [u,v] (storePair M j u v) := by
  constructor
  · rw [Block.holdsList_cons_iff,Block.holdsList_cons_iff]
    simp [storePair,Block.holdsList_nil]
  intro l hl
  change l < j ∨ j+2 ≤ l at hl
  rw [storePair,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

variable {V : Type} {key : V → ℕ} {A : Indexed.Mask V}

def words (key : V → ℕ) : List (V × V) → List ℕ
  | [] => []
  | (u,v)::es => key u :: key v :: words key es

@[simp] theorem length_words (key : V → ℕ) (es : List (V × V)) :
    (words key es).length = 2*es.length := by
  induction es with
  | nil => rfl
  | cons z es ih => simp [words,ih,Nat.mul_succ]

def chosen (A : Indexed.Mask V) (z : V × V) := A z.1 && A z.2

structure Marks (M : Mem) (key : V → ℕ) (A : Indexed.Mask V) (h i : ℕ) : Prop where
  below : ∀ v, key v+h < i
  read : ∀ v, M (key v+h) = (A v).toNat

theorem Marks.frame (hm : Marks M key A h i) (hij : i ≤ j)
    (hw : Writes M j xs N) (hie : i ≤ e) : Marks N key A h e := by
  refine ⟨fun v => (hm.below v).trans_le hie,fun v => ?_⟩
  exact (hw.away _ (.inl ((hm.below v).trans_le hij))).trans (hm.read _)

/-- Stop at the test just beyond the last record in this array. -/
private theorem scan (es : List (V × V)) (hm : Marks M key A h i)
    (hr : Block.HoldsList i (words key es) M) (he : i+2*es.length = e)
    (hj : e ≤ j) (hw : Fits w (j+2*es.length)) :
    let out := words key (es.filter (chosen A))
    ∃ N x y r l, l ≤ 16*es.length ∧ Writes M j out N ∧
      Run w 0 ⟨M,i,e,f,j,p,m,a,b,t,h⟩ 0 ⟨N,e,e,f,j+out.length,p,m,x,y,r,h⟩ l := by
  induction es generalizing i j M a b t with
  | nil =>
    have : i = e := by simpa using he
    subst i
    exact ⟨M,a,b,t,0,le_rfl,blank,.refl _⟩
  | cons z es ih =>
    rcases z with ⟨u,v⟩
    rw [List.length_cons,Nat.mul_succ] at he hw
    obtain ⟨hu,hv,hr⟩ := (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    obtain ⟨x,y,r,l,hl,run⟩ := record (a := a) (b := b) (t := t) (p := p) (m := m) (f := f)
      (key u) (key v) (by omega) (hw.of_le (by omega)) hj hu hv
      (hm.below u) (hm.below v) _ _ (hm.read u) (hm.read v)
    dsimp only
    by_cases keep : (A u && A v) = true
    · simp only [keep,if_true] at run
      have hx := pair (M := M) (j := j) (key u) (key v)
      have hm' := hm.frame (by omega) hx (show i ≤ i+2 by omega)
      have hr' := hr.frame (mem' := storePair M j (key u) (key v)) fun z _ hz =>
        hx.away _ (.inl (by rw [length_words] at hz; omega))
      obtain ⟨P,d,g,s,l',hl',hp,go⟩ := ih (j := j+2) (a := x) (b := y) (t := r)
        hm' hr' (by omega) (by omega) (hw.of_le (by omega))
      rw [List.filter_cons_of_pos (show chosen A (u,v) from keep)]
      refine ⟨P,d,g,s,l+l',by rw [List.length_cons]; omega,hx.append hp,?_⟩
      have H := run.trans go
      simp only [words,List.length_cons]
      rwa [show j+((words key (es.filter (chosen A))).length+1+1) =
        j+2+(words key (es.filter (chosen A))).length by omega]
    · simp only [keep] at run
      obtain ⟨P,d,g,s,l',hl',hp,go⟩ := ih (j := j) (a := x) (b := y) (t := r)
        (hm.frame (by omega) (blank (j := j)) (show i ≤ i+2 by omega))
        hr (by omega) hj (hw.of_le (by omega))
      rw [List.filter_cons_of_neg (show ¬chosen A (u,v) from keep)]
      exact ⟨P,d,g,s,l+l',by rw [List.length_cons]; omega,hp,run.trans go⟩

private theorem switch :
    Run w 0 ⟨M,e,e,f,j,0,m,a,b,t,h⟩ 0 ⟨M,e,f,f,j,1,j,a,b,t,h⟩ 6 := by
  refine test (.eq 2 3) 16 rfl rfl ?_
  refine skip (.eq 6 1) 21 rfl (by decide : (0:ℕ) ≠ 1) ?_
  refine copy 7 5 rfl (by decide) ?_
  refine copy 3 4 rfl (by decide) ?_
  refine copy 6 1 rfl (by decide) ?_
  exact jump rfl (.refl _)

private theorem finish :
    Run w 0 ⟨M,e,e,e,j,1,m,a,b,t,h⟩ 21 ⟨M,e,e,e,j,1,m,a,b,t,h⟩ 2 := by
  refine test (.eq 2 3) 16 rfl rfl ?_
  exact test (.eq 6 1) 21 rfl rfl (.refl _)

def diag (vs : List V) := vs.map fun v => (v,v)

def vertices (key : V → ℕ) (d : Indexed.Data V) := words key (diag d.vs)
def arcs (key : V → ℕ) (d : Indexed.Data V) := words key d.es
def pack (key : V → ℕ) (d : Indexed.Data V) := vertices key d ++ arcs key d

@[simp] theorem length_vertices (key : V → ℕ) (d : Indexed.Data V) :
    (vertices key d).length = 2*d.vs.length := by simp [vertices,diag]

@[simp] theorem length_pack (key : V → ℕ) (d : Indexed.Data V) :
    (pack key d).length = 2*d.vs.length+2*d.es.length := by simp [pack,arcs]

def entry (M : Mem) (d : Indexed.Data V) (i j h : ℕ) : Bank :=
  ⟨M,i,i+2*d.vs.length,i+2*d.vs.length+2*d.es.length,j,0,0,0,0,0,h⟩

variable [Fintype V]

def childKey (key : V → ℕ) (A : Indexed.Mask V) (u : ↥(Indexed.read A)) := key u.val

theorem injective (hk : Function.Injective key) (A : Indexed.Mask V) :
    Function.Injective (childKey key A) :=
  fun _ _ he => Subtype.ext (hk he)

open Indexed.Data in
theorem induced_vertices (key : V → ℕ) (d : Indexed.Data V) (A : Indexed.Mask V) :
    vertices (childKey key A) (d.induce A).val =
      words key ((diag d.vs).filter (chosen A)) := by
  simp only [vertices,induce,Indexed.Code.val_bind,Indexed.Code.val_pure,
    Indexed.Code.val_keepMap]
  induction d.vs with
  | nil => rfl
  | cons u us ih =>
    by_cases hu : A u = true <;>
      simp [diag,keepVertex,hu,chosen,words,childKey] at ih ⊢ <;> exact ih

open Indexed.Data in
theorem induced_arcs (key : V → ℕ) (d : Indexed.Data V) (A : Indexed.Mask V) :
    arcs (childKey key A) (d.induce A).val =
      words key (d.es.filter (chosen A)) := by
  simp only [arcs,induce,Indexed.Code.val_bind,Indexed.Code.val_pure,
    Indexed.Code.val_keepMap]
  induction d.es with
  | nil => rfl
  | cons z es ih =>
    rcases z with ⟨u,v⟩
    by_cases hu : A u = true <;> by_cases hv : A v = true <;>
      simp [keepArc,hu,hv,chosen,words,childKey] at ih ⊢ <;> exact ih

def result (key : V → ℕ) (d : Indexed.Data V) (A : Indexed.Mask V) :=
  pack (childKey key A) (d.induce A).val

theorem result_le (key : V → ℕ) (d : Indexed.Data V) (A : Indexed.Mask V) :
    (result key d A).length ≤ (pack key d).length := by
  unfold result
  rw [length_pack key d,pack,induced_vertices,induced_arcs,List.length_append,
    length_words,length_words]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    simpa [diag] using List.length_filter_le (chosen A) (diag d.vs)
  · exact Nat.mul_le_mul_left _ (List.length_filter_le _ _)

/-- The final registers delimit the two new arrays in memory. The step
count here includes the actual halt at position 21. -/
structure Produces (w : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (A : Indexed.Mask V) (i j h : ℕ) : Prop where
  written : Writes M j (result key d A) N
  trace : ∃ y : Bank, ∃ s,
    Run w 0 (entry M d i j h) 21 y s ∧ s+1 ≤ 16*d.vol ∧ y.mem = N ∧
    y.mid = j+(vertices (childKey key A) (d.induce A).val).length ∧
    y.j = j+(result key d A).length

theorem produce (d : Indexed.Data V) (hm : Marks M key A h i)
    (hr : Block.HoldsList i (pack key d) M) (hj : i+(pack key d).length ≤ j)
    (hw : Fits w (j+(pack key d).length)) :
    ∃ N, Produces w M N key d A i j h := by
  obtain ⟨hv,ha⟩ := Block.holdsList_append_iff.mp hr
  rw [length_vertices] at ha
  rw [length_pack] at hj hw
  let e := i+2*d.vs.length
  let f := e+2*d.es.length
  obtain ⟨N,a,b,r,l,hl,hwv,rv⟩ := scan (p := 0) (m := 0) (a := 0) (b := 0)
    (t := 0) (f := f) (e := e) (j := j) (diag d.vs) hm hv
    (by simp [diag,e]) (by unfold e; omega) (hw.of_le (by simp [diag]))
  rw [← induced_vertices] at hwv rv
  rw [show (diag d.vs).length = d.vs.length by simp [diag]] at hl
  have hlen : (vertices (childKey key A) (d.induce A).val).length ≤ 2*d.vs.length := by
    rw [induced_vertices,length_words]
    apply Nat.mul_le_mul_left
    simpa [diag] using List.length_filter_le (chosen A) (diag d.vs)
  have ha' := ha.frame (mem' := N) fun z _ hz => hwv.away _ (.inl (by
    unfold arcs at hz
    rw [length_words] at hz
    omega))
  let j' := j+(vertices (childKey key A) (d.induce A).val).length
  obtain ⟨P,x,y,z,s,hs,hwa,ra⟩ := scan (p := 1) (m := j') (a := a) (b := b) (t := r)
    (f := f) (e := f) (j := j') d.es
    (hm.frame (by omega) hwv (show i ≤ e by unfold e; omega)) ha'
    rfl (by unfold f e j'; omega) (hw.of_le (by unfold j'; omega))
  rw [← induced_arcs] at hwa ra
  have r₁ := rv.trans switch
  have r₂ := (r₁.trans ra).trans finish
  refine ⟨P,hwv.append hwa,_,_,r₂,?_,rfl,rfl,?_⟩
  · unfold Indexed.Data.vol
    omega
  · change j'+(arcs (childKey key A) (d.induce A).val).length = _
    rw [result,pack,List.length_append,← Nat.add_assoc]

theorem Produces.halt {d : Indexed.Data V} (r : Produces w M N key d A i j h) :
    ∃ s ≤ 16*d.vol, run w program (16*d.vol) ⟨0,(entry M d i j h).data⟩ =
      some (j+(result key d A).length,s) := by
  obtain ⟨y,s,hRun,hs,_,_,he⟩ := r.trace
  have hstop : step w program ⟨21,y.data⟩ = .halt y.j :=
    step_halt (i := 5) (s := ⟨21,y.data⟩) rfl
  have hx := Executes.of_runs hRun (Executes.halt hstop)
  rw [he] at hx
  exact ⟨s+1,hs,run_mono hx.run_eq hs⟩

/-- Comparison with the actual indexed charge for one induction. -/
theorem indexed_time (d : Indexed.Data V) (A : Indexed.Mask V) :
    16*d.vol ≤ 8*(d.induce A).time := by
  simp only [Indexed.Data.induce,Indexed.Code.time_bind,Indexed.Code.time_keepMap,
    Indexed.Code.time_pure,Indexed.Data.vol]
  omega

/-- Two calls share their input. The second starts exactly at the first
call's returned cursor. The conclusion describes both arrays in the
same memory, including the frame outside the two arrays. -/
theorem children (d : Indexed.Data V) (p : Indexed.Division V) {g : ℕ}
    (ha : Marks M key p.A h i) (hb : Marks M key p.B g i)
    (hr : Block.HoldsList i (pack key d) M) (hj : i+(pack key d).length ≤ j)
    (hw : Fits w (j+2*(pack key d).length)) :
    ∃ N P, Produces w M N key d p.A i j h ∧
      Produces w N P key d p.B i (j+(result key d p.A).length) g ∧
      Writes M j (result key d p.A ++ result key d p.B) P := by
  obtain ⟨N,u⟩ := produce d ha hr hj (hw.of_le (by omega))
  have hb' := hb.frame (by omega) u.written le_rfl
  have hr' := hr.frame (mem' := N) fun z _ hz => u.written.away _ (.inl (by omega))
  have := result_le key d p.A
  obtain ⟨P,v⟩ := produce (j := j+(result key d p.A).length) d hb' hr'
    (by omega) (hw.of_le (by omega))
  exact ⟨N,P,u,v,u.written.append v.written⟩

/-- The one-past cursor must also fit. R is the capacity of each root
mask bank, independently of the length of a current child list. -/
def width (R L : ℕ) := (2*R+3*L+1).log2+1

theorem room (R L : ℕ) : Fits (width R L) (2*R+L+2*L) := by
  have h : 2*R+3*L+1 < 2^((2*R+3*L+1).log2+1) :=
    (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  unfold Fits width
  omega

theorem packed_children (d : Indexed.Data V) (p : Indexed.Division V) (R : ℕ)
    (hk : ∀ v, key v < R)
    (ha : ∀ v, M (key v) = (p.A v).toNat)
    (hb : ∀ v, M (key v+R) = (p.B v).toNat)
    (hr : Block.HoldsList (2*R) (pack key d) M) :
    let L := (pack key d).length
    let j := 2*R+L
    ∃ N P, Produces (width R L) M N key d p.A (2*R) j 0 ∧
      Produces (width R L) N P key d p.B (2*R) (j+(result key d p.A).length) R ∧
      Writes M j (result key d p.A ++ result key d p.B) P := by
  exact children d p ⟨fun v => by have := hk v; omega,ha⟩
    ⟨fun v => by have := hk v; omega,hb⟩ hr le_rfl (room _ _)

omit [Fintype V] in
theorem bounded {d : Indexed.Data V} (hm : ∀ z, Fits w (M z))
    (hh : h ≤ i) (hj : i+2*d.vs.length+2*d.es.length ≤ j)
    (hw : Fits w j) (ho : Fits w 1) {z : State 12}
    (hr : Runs w program ⟨0,(entry M d i j h).data⟩ z t) : z.data.Bounded w := by
  apply hr.bounded
  refine ⟨?_,hm⟩
  intro r
  fin_cases r <;> first | exact ho | exact fits_zero w | exact hw |
    (apply hw.of_le; simp [entry,Bank.data]; omega)

end DFVS.Flat.Induce
