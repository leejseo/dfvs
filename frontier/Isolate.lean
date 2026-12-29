import Induce

/-!
# Saving all arc arrays during the descent of restoreList

The list of vertices to isolate occupies consecutive key words. The
original arc array is in the first slot. Each slot begins with its
absolute end address and contains two words per arc. The machine visits
the key list once and writes the next slot without changing previous
slots. The unchanged vertex array is shared by all the graphs.
-/
namespace DFVS.Flat.Isolate
open Cslib.WordRAM
open Induce (Mem Writes)

/-- Registers 0 through 4 hold one, the list cursor, list limit, current
slot and stride. Registers 5 through 10 hold the chosen key, arc cursor,
arc limit, output cursor, and the two endpoint keys. -/
def program : Program .standard 11 := [
  .branch (.eq 1 2) 21, .op (.load 5 1), .op (.bin .add 1 1 0),
  .op (.bin .add 6 3 0), .op (.load 7 3), .op (.bin .add 3 3 4),
  .op (.bin .add 8 3 0),
  -- 7. Drop a pair if either endpoint is the current key.
  .branch (.eq 6 7) 19, .op (.load 9 6), .op (.bin .add 6 6 0),
  .op (.load 10 6), .op (.bin .add 6 6 0),
  .branch (.eq 9 5) 7, .branch (.eq 10 5) 7,
  .op (.store 8 9), .op (.bin .add 8 8 0),
  .op (.store 8 10), .op (.bin .add 8 8 0), .jump 7,
  -- 19. Store the new end and resume the outer loop.
  .op (.store 3 8), .jump 0, .halt 3]

theorem fixed : program.length = 22 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  p : ℕ
  f : ℕ
  base : ℕ
  stride : ℕ
  v : ℕ
  i : ℕ
  e : ℕ
  j : ℕ
  x : ℕ
  y : ℕ

def Bank.data (z : Bank) : Data 11 :=
  ⟨![1,z.p,z.f,z.base,z.stride,z.v,z.i,z.e,z.j,z.x,z.y],z.mem⟩

private def Bank.put (z : Bank) (r : Fin 11) (u : ℕ) :=
  match r.val with
  | 1 => {z with p := u}
  | 3 => {z with base := u}
  | 5 => {z with v := u}
  | 6 => {z with i := u}
  | 7 => {z with e := u}
  | 8 => {z with j := u}
  | 9 => {z with x := u}
  | 10 => {z with y := u}
  | _ => z

private theorem Bank.set (z : Bank) (r : Fin 11) (u : ℕ)
    (hr : r.val ≠ 0 ∧ r.val ≠ 2 ∧ r.val ≠ 4) :
    z.data.set r u = (z.put r u).data := by
  apply Data.ext
  · funext s
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) hr) | (fin_cases s <;> rfl)
  · fin_cases r <;> rfl

abbrev Run (w pc : ℕ) (x : Bank) (q : ℕ) (y : Bank) (steps : ℕ) :=
  Runs w program ⟨pc,x.data⟩ ⟨q,y.data⟩ steps

variable {w pc q t : ℕ} {x y : Bank}

private theorem test (c : Cond 11) (j : ℕ) (hp : program[pc]? = some (.branch c j))
    (hc : c.Holds x.data) (r : Run w j x q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) hp,if_pos hc]

private theorem skip (c : Cond 11) (j : ℕ) (hp : program[pc]? = some (.branch c j))
    (hc : ¬c.Holds x.data) (r : Run w (pc+1) x q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) hp,if_neg hc]

private theorem load (a b : Fin 11) (v : ℕ) (hp : program[pc]? = some (.op (.load a b)))
    (ha : a.val ≠ 0 ∧ a.val ≠ 2 ∧ a.val ≠ 4) (hv : x.mem (x.data.regs b) = v)
    (r : Run w (pc+1) (x.put a v) q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_load,Bank.set _ _ _ ha,← hv]
  rfl

private theorem plus (a b c : Fin 11) (v : ℕ)
    (hp : program[pc]? = some (.op (.bin .add a b c)))
    (ha : a.val ≠ 0 ∧ a.val ≠ 2 ∧ a.val ≠ 4)
    (hv : x.data.regs b + x.data.regs c = v) (hw : Fits w v)
    (r : Run w (pc+1) (x.put a v) q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_bin,BinOp.eval,hv,Data.put_of_fits hw,Bank.set _ _ _ ha]

private theorem save (a b : Fin 11) (i v : ℕ) (hp : program[pc]? = some (.op (.store a b)))
    (hi : x.data.regs a = i) (hv : x.data.regs b = v)
    (r : Run w (pc+1) {x with mem := Function.update x.mem i v} q y t) :
    Run w pc x q y (t+1) := by
  subst i v
  exact r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp rfl)

variable {M N : Mem} {p f b C k i e j a c : ℕ}

private theorem beginPair {u v : ℕ} (hi : i+2 ≤ e) (he : Fits w e)
    (hu : M i = u) (hv : M (i+1) = v) :
    Run w 7 ⟨M,p,f,b,C,k,i,e,j,a,c⟩ 12 ⟨M,p,f,b,C,k,i+2,e,j,u,v⟩ 5 := by
  refine skip (.eq 6 7) 19 rfl (show i ≠ e by omega) ?_
  refine load 9 6 u rfl (by decide) hu ?_
  refine plus 6 6 0 (i+1) rfl (by decide) rfl (he.of_le (by omega)) ?_
  refine load 10 6 v rfl (by decide) hv ?_
  exact plus 6 6 0 (i+2) rfl (by decide) rfl (he.of_le hi) (.refl _)

private theorem retain {u v : ℕ} (hu : u ≠ k) (hv : v ≠ k) (hj : Fits w (j+2)) :
    Run w 12 ⟨M,p,f,b,C,k,i,e,j,u,v⟩ 7
      ⟨Induce.storePair M j u v,p,f,b,C,k,i,e,j+2,u,v⟩ 7 := by
  refine skip (.eq 9 5) 7 rfl hu ?_
  refine skip (.eq 10 5) 7 rfl hv ?_
  refine save 8 9 j u rfl rfl rfl ?_
  refine plus 8 8 0 (j+1) rfl (by decide) rfl (hj.of_le (by omega)) ?_
  refine save 8 10 (j+1) v rfl rfl rfl ?_
  refine plus 8 8 0 (j+2) rfl (by decide) rfl hj ?_
  exact .single (step_jump (t := 7) rfl)

private theorem reject {u v : ℕ} (h : u = k ∨ v = k) :
    ∃ l ≤ 2, Run w 12 ⟨M,p,f,b,C,k,i,e,j,u,v⟩ 7 ⟨M,p,f,b,C,k,i,e,j,u,v⟩ l := by
  by_cases hu : u = k
  · exact ⟨1,by decide,test (.eq 9 5) 7 rfl hu (.refl _)⟩
  refine ⟨2,le_rfl,skip (.eq 9 5) 7 rfl hu ?_⟩
  exact test (.eq 10 5) 7 rfl (h.resolve_left hu) (.refl _)

private theorem pair (u v : ℕ) : Writes M j [u,v] (Induce.storePair M j u v) := by
  constructor
  · rw [Block.holdsList_cons_iff,Block.holdsList_cons_iff]
    simp [Induce.storePair,Block.holdsList_nil]
  intro l hl
  change l < j ∨ j+2 ≤ l at hl
  rw [Induce.storePair,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

variable {V : Type} [DecidableEq V] {key : V → ℕ} {d : Indexed.Data V}

def keep (v : V) (e : V × V) := !(Indexed.single v e.1 || Indexed.single v e.2)

private theorem scan (v : V) (es : List (V × V)) (hk : Function.Injective key)
    (hr : Block.HoldsList i (Induce.words key es) M) (he : i+2*es.length = e)
    (hj : e ≤ j) (hw : Fits w (j+2*es.length)) :
    let out := Induce.words key (es.filter (keep v))
    ∃ N x y l, l ≤ 12*es.length ∧ Writes M j out N ∧
      Run w 7 ⟨M,p,f,b,C,key v,i,e,j,a,c⟩ 19
        ⟨N,p,f,b,C,key v,e,e,j+out.length,x,y⟩ (l+1) := by
  induction es generalizing i j M a c with
  | nil =>
    have : i = e := by simpa using he
    subst i
    exact ⟨M,a,c,0,le_rfl,⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩,
      test (.eq 6 7) 19 rfl rfl (.refl _)⟩
  | cons z es ih =>
    rcases z with ⟨u,r⟩
    rw [List.length_cons,Nat.mul_succ] at he hw
    obtain ⟨hu,hr,hs⟩ := (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have step := beginPair (p := p) (f := f) (b := b) (C := C) (k := key v)
      (j := j) (a := a) (c := c) (e := e) (by omega) (hw.of_le (by omega)) hu hr
    dsimp only
    by_cases h : keep v (u,r) = true
    · have hn : u ≠ v ∧ r ≠ v := by simpa [keep,Indexed.single] using h
      have hpair := pair (M := M) (j := j) (key u) (key r)
      have hs' := hs.frame (mem' := Induce.storePair M j (key u) (key r))
        (fun z _ hz => hpair.away z (.inl (by rw [Induce.length_words] at hz; omega)))
      obtain ⟨P,x,y,l,hl,hp,go⟩ := ih (j := j+2) (a := key u) (c := key r)
        hs' (by omega) (by omega) (hw.of_le (by omega))
      have step' := step.trans (retain (hk.ne hn.1) (hk.ne hn.2) (hw.of_le (by omega)))
      rw [List.filter_cons_of_pos h]
      refine ⟨P,x,y,12+l,by rw [List.length_cons]; omega,hpair.append hp,?_⟩
      simp only [Induce.words,List.length_cons]
      rw [show j+((Induce.words key (es.filter (keep v))).length+1+1) =
        j+2+(Induce.words key (es.filter (keep v))).length by omega]
      exact step'.trans go
    · have hn : key u = key v ∨ key r = key v := by
        have hu : u = v ∨ r = v := by apply or_iff_not_imp_left.mpr; simpa [keep,Indexed.single] using h
        exact hu.imp (congrArg key) (congrArg key)
      obtain ⟨t,ht,drop⟩ := reject (M := M) (p := p) (f := f) (b := b) (C := C)
        (i := i+2) (j := j) (e := e) (w := w) hn
      obtain ⟨P,x,y,l,hl,hp,go⟩ := ih (j := j) (a := key u) (c := key r)
        hs (by omega) hj (hw.of_le (by omega))
      rw [List.filter_cons_of_neg h]
      exact ⟨P,x,y,5+t+l,by rw [List.length_cons]; omega,hp,(step.trans drop).trans go⟩

/-- Header and surviving arcs. The graph's vertex list is kept separately. -/
def slot (key : V → ℕ) (d : Indexed.Data V) (b : ℕ) :=
  (b+1+2*d.es.length) :: Induce.arcs key d

omit [DecidableEq V] in
@[simp] theorem slot_length (key : V → ℕ) (d : Indexed.Data V) (b : ℕ) :
    (slot key d b).length = 2*d.es.length+1 := by simp [slot,Induce.arcs]

def next (d : Indexed.Data V) (v : V) := (d.isolate (Indexed.single v)).val

@[simp] theorem next_vertices (v : V) : (next d v).vs = d.vs := by
  rw [next,Indexed.Data.val_isolate]

theorem next_arcs (v : V) : (next d v).es = d.es.filter (keep v) := by
  rw [next,Indexed.Data.val_isolate]
  rfl

theorem next_le (v : V) : (next d v).es.length ≤ d.es.length := by
  rw [next_arcs]
  exact List.length_filter_le _ _

private theorem start {u : ℕ} (hp : p < f) (hf : f ≤ b)
    (hw : Fits w (b+C+1)) (hu : M p = u) (hm : M b = e) :
    Run w 0 ⟨M,p,f,b,C,k,i,q,j,a,c⟩ 7 ⟨M,p+1,f,b+C,C,u,b+1,e,b+C+1,a,c⟩ 7 := by
  refine skip (.eq 1 2) 21 rfl hp.ne ?_
  refine load 5 1 u rfl (by decide) hu ?_
  refine plus 1 1 0 (p+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine plus 6 3 0 (b+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 7 3 e rfl (by decide) hm ?_
  refine plus 3 3 4 (b+C) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  exact plus 8 3 0 (b+C+1) rfl (by decide) rfl hw (.refl _)

private theorem close :
    Run w 19 ⟨M,p,f,b,C,k,e,e,j,a,c⟩ 0
      ⟨Function.update M b j,p,f,b,C,k,e,e,j,a,c⟩ 2 := by
  refine save 3 8 b j rfl rfl rfl ?_
  exact .single (step_jump (t := 0) rfl)

private theorem header {xs : List ℕ} (u : ℕ) (h : Writes M (b+1) xs N) :
    Writes M b (u::xs) (Function.update N b u) := by
  constructor
  · rw [Block.holdsList_cons_iff]
    exact ⟨Function.update_self _ _ _,h.held.frame fun z hz _ =>
      Function.update_of_ne (by omega) _ _⟩
  · intro z hz
    rw [List.length_cons] at hz
    rw [Function.update_of_ne (by omega)]
    exact h.away z (by omega)

/-- A single new slot is written in one traversal of the current arc list. -/
theorem isolate (v : V) (hk : Function.Injective key)
    (hp : p < f) (hf : f ≤ b) (hu : M p = key v)
    (hc : 2*d.es.length+1 ≤ C) (hw : Fits w (b+C+C))
    (hd : Block.HoldsList b (slot key d b) M) :
    ∃ N k' i' e' j' a' c' l, l ≤ 12*d.es.length+10 ∧
      Writes M (b+C) (slot key (next d v) (b+C)) N ∧
      Run w 0 ⟨M,p,f,b,C,k,i,e,j,a,c⟩ 0 ⟨N,p+1,f,b+C,C,k',i',e',j',a',c'⟩ l := by
  obtain ⟨he,hr⟩ := Block.holdsList_cons_iff.mp hd
  have hstart := start (k := k) (i := i) (q := e) (j := j) (a := a) (c := c) (C := C)
    hp hf (hw.of_le (by omega)) hu he
  obtain ⟨N,x,y,l,hl,hN,run⟩ := scan (p := p+1) (f := f) (b := b+C) (C := C)
    (j := b+C+1) (a := a) (c := c) v d.es hk hr rfl
    (by omega) (hw.of_le (by omega))
  have h := (hstart.trans run).trans close
  refine ⟨_,_,_,_,_,_,_,_,by omega,?_,h⟩
  rw [slot,Induce.arcs,next_arcs]
  have H := header (b+C+1+(Induce.words key (d.es.filter (keep v))).length) hN
  rw [Induce.length_words] at H ⊢
  exact H

/-- The graph at depth j is the one obtained by isolating the first j
vertices in the given order. All slots describe the same vertex list. -/
def graphAt (d : Indexed.Data V) (L : List V) (j : ℕ) :=
  (L.take j).foldl next d

theorem graphAt_vertices (d : Indexed.Data V) (L : List V) (j : ℕ) :
    (graphAt d L j).vs = d.vs := by
  induction L generalizing j d with
  | nil => simp [graphAt]
  | cons v L ih =>
    cases j with
    | zero => rfl
    | succ j => exact (ih (next d v) j).trans (next_vertices v)

theorem graphAt_le (d : Indexed.Data V) (L : List V) (j : ℕ) :
    (graphAt d L j).es.length ≤ d.es.length := by
  induction L generalizing j d with
  | nil => simp [graphAt]
  | cons v L ih =>
    cases j with
    | zero => exact le_rfl
    | succ j => exact (ih (next d v) j).trans (next_le v)

def Saved (M : Mem) (key : V → ℕ) (d : Indexed.Data V) (L : List V) (b C : ℕ) : Prop :=
  ∀ j, j ≤ L.length →
    Block.HoldsList (b+j*C) (slot key (graphAt d L j) (b+j*C)) M

def cost (d : Indexed.Data V) : List V → ℕ
  | [] => 2
  | v::L => 12*d.es.length+10 + cost (next d v) L

def indexed (d : Indexed.Data V) : List V → ℕ
  | [] => 0
  | v::L => (d.isolate (Indexed.single v)).time + indexed (next d v) L

theorem cost_le (d : Indexed.Data V) (L : List V) :
    cost d L ≤ 6*indexed d L+2 := by
  induction L generalizing d with
  | nil => exact le_rfl
  | cons v L ih =>
    rw [cost,indexed,Indexed.Data.time_isolate]
    have := ih (next d v)
    omega

theorem cost_length (d : Indexed.Data V) (L : List V) :
    cost d L ≤ L.length*(12*d.es.length+10)+2 := by
  induction L generalizing d with
  | nil => simp [cost]
  | cons v L ih =>
    rw [cost,List.length_cons,Nat.succ_mul L.length]
    have h := next_le (d := d) v
    have := (ih (next d v)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left L.length (show 12*(next d v).es.length+10 ≤ 12*d.es.length+10 by omega)) 2)
    omega

private theorem descend (L : List V) (hk : Function.Injective key)
    (hp : p+L.length = f) (hf : f ≤ b)
    (hl : Block.HoldsList p (L.map key) M)
    (hc : 2*d.es.length+1 ≤ C) (hw : Fits w (b+(L.length+1)*C))
    (hd : Block.HoldsList b (slot key d b) M) :
    ∃ z l, Run w 0 ⟨M,p,f,b,C,k,i,e,j,a,c⟩ 21 z l ∧ l+1 ≤ cost d L ∧
      z.base = b+L.length*C ∧ Saved z.mem key d L b C ∧
      ∀ r, r < b+C ∨ b+(L.length+1)*C ≤ r → z.mem r = M r := by
  induction L generalizing M p b k i e j a c d with
  | nil =>
    have : p = f := by simpa using hp
    subst p
    refine ⟨_,1,test (.eq 1 2) 21 rfl rfl (.refl _),le_rfl,by simp,?_,fun _ _ => rfl⟩
    intro u hu
    have : u = 0 := by simpa using hu
    subst u
    simpa [graphAt] using hd
  | cons v L ih =>
    rw [List.length_cons] at hp hw
    rw [Nat.succ_mul] at hw
    obtain ⟨hu,hl⟩ := Block.holdsList_cons_iff.mp hl
    obtain ⟨N,k',i',e',j',a',c',t,ht,writes,run⟩ :=
      isolate (k := k) (i := i) (e := e) (j := j) (a := a) (c := c)
        v hk (by omega) hf hu hc
        (hw.of_le (by have := Nat.le_mul_of_pos_left C (show 0 < L.length+1 by omega); omega)) hd
    have hnc : 2*(next d v).es.length+1 ≤ C := by have := next_le (d := d) v; omega
    have hl' := hl.frame (mem' := N) fun z _ hz =>
      writes.away z (.inl (by rw [List.length_map] at hz; omega))
    obtain ⟨z,l,tail,htail,hbase,saved,frame⟩ :=
      ih (k := k') (i := i') (e := e') (j := j') (a := a') (c := c')
        (by omega) (by omega) hl' hnc (hw.of_le (by omega)) writes.held
    refine ⟨z,t+l,run.trans tail,?_,?_,?_,?_⟩
    · rw [cost]; omega
    · rw [List.length_cons,Nat.succ_mul]; omega
    · intro r hr
      cases r with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        refine hd.frame fun x _ hx => ?_
        rw [slot_length] at hx
        exact (frame _ (.inl (by omega))).trans (writes.away _ (.inl (by omega)))
      | succ r =>
        have hm := saved r (Nat.le_of_succ_le_succ hr)
        rw [show b+(r+1)*C = b+C+r*C by rw [Nat.succ_mul]; omega]
        exact hm
    · intro r hr
      rw [List.length_cons,Nat.succ_mul] at hr
      have hlen : (slot key (next d v) (b+C)).length ≤ C := by rwa [slot_length]
      have := Nat.le_mul_of_pos_left C (show 0 < L.length+1 by omega)
      exact (frame _ (by omega)).trans (writes.away _ (by omega))

def entry (M : Mem) (p n b C : ℕ) : Bank := ⟨M,p,p+n,b,C,0,0,0,0,0,0⟩

structure Descent (w : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (L : List V) (p b C : ℕ) : Prop where
  saved : Saved N key d L b C
  frame : ∀ z, z < b+C ∨ b+(L.length+1)*C ≤ z → N z = M z
  trace : ∃ z t, Run w 0 (entry M p L.length b C) 21 z t ∧ t+1 ≤ cost d L ∧
    z.mem = N ∧ z.base = b+L.length*C
  halt : ∃ t ≤ cost d L, run w program (cost d L) ⟨0,(entry M p L.length b C).data⟩ =
    some (b+L.length*C,t)

theorem execute (L : List V) (hk : Function.Injective key)
    (hp : p+L.length ≤ b) (hl : Block.HoldsList p (L.map key) M)
    (hc : 2*d.es.length+1 ≤ C) (hw : Fits w (b+(L.length+1)*C))
    (hd : Block.HoldsList b (slot key d b) M) :
    ∃ N, Descent w M N key d L p b C := by
  obtain ⟨z,l,hr,ht,he,hg,hf⟩ := descend (k := 0) (i := 0) (e := 0) (j := 0) (a := 0)
    (c := 0) L hk rfl hp hl hc hw hd
  refine ⟨z.mem,hg,hf,⟨z,l,hr,ht,rfl,he⟩,l+1,ht,?_⟩
  have hx : step w program ⟨21,z.data⟩ = .halt z.base :=
    step_halt (i := 3) (s := ⟨21,z.data⟩) rfl
  rw [he] at hx
  exact run_mono (Executes.of_runs hr (Executes.halt hx)).run_eq ht

variable {L : List V}

/-- A second view of the same descent. Each frame will be used after
the frames farther down the list, starting with the all-zero answer. -/
def frames (d : Indexed.Data V) : List V → List (Indexed.Data V × V)
  | [] => []
  | v::L => (d,v) :: frames (next d v) L

@[simp] theorem frames_length (d : Indexed.Data V) (L : List V) :
    (frames d L).length = L.length := by
  induction L generalizing d with
  | nil => rfl
  | cons v L ih => rw [frames,List.length_cons,ih,List.length_cons]

theorem frames_get (d : Indexed.Data V) (L : List V) (j : ℕ) (hj : j < L.length) :
    (frames d L)[j]? = some (graphAt d L j,L[j]) := by
  induction L generalizing j d with
  | nil => simp at hj
  | cons v L ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (next d v) j (Nat.lt_of_succ_lt_succ hj)

/-- At every return, all three parts of the frame are available in the
same memory. The shared vertex array and the keys precede slot zero. -/
theorem Descent.recover (h : Descent w M N key d L p b C)
    (hp : p+L.length ≤ b) (hl : Block.HoldsList p (L.map key) M)
    (hq : q+2*d.vs.length ≤ b) (hv : Block.HoldsList q (Induce.vertices key d) M)
    (j : ℕ) (hj : j < L.length) :
    ∃ g v, (frames d L)[j]? = some (g,v) ∧ N (p+j) = key v ∧
      Block.HoldsList q (Induce.vertices key g) N ∧
      Block.HoldsList (b+j*C) (slot key g (b+j*C)) N := by
  refine ⟨graphAt d L j,L[j],frames_get d L j hj,?_,?_,h.saved _ hj.le⟩
  · rw [h.frame _ (.inl (by omega)),hl.get j (by simpa using hj),List.getElem_map]
  · rw [Induce.vertices,graphAt_vertices]
    exact hv.frame fun z _ hz => h.frame _ (.inl (by rw [Induce.length_vertices] at hz; omega))

abbrev Solver (V : Type) :=
  Indexed.Data V → Indexed.Mask V → ℕ → Indexed.Code (Option (Indexed.Mask V))

/-- The indexed work on the way back. In addition to the selected
continuation we retain the two bind transitions of restoreList. -/
def unwind (f : Solver V) (k : ℕ) :
    List (Indexed.Data V × V) → Option (Indexed.Mask V) × ℕ
  | [] => (some Indexed.zero,1)
  | (g,v)::rest =>
    let z := unwind f k rest
    let a := match z.1 with
      | none => (pure none : Indexed.Code (Option (Indexed.Mask V)))
      | some x => g.restoreOne f k v x
    (a.val,z.2+a.time+2)

/-- Replacing all isolations leaves the other branches, their order and
the actual calls of restoreOne unchanged. -/
theorem restore_eq (d : Indexed.Data V) (f : Solver V) (k : ℕ) (L : List V) :
    (d.restoreList f k L).val = (unwind f k (frames d L)).1 ∧
    (d.restoreList f k L).time = indexed d L + (unwind f k (frames d L)).2 := by
  induction L generalizing d with
  | nil => exact ⟨rfl,rfl⟩
  | cons v L ih =>
    obtain ⟨hv,ht⟩ := ih (next d v)
    rw [Indexed.Data.restoreList,frames,unwind,indexed]
    simp only [Indexed.Code.val_bind,Indexed.Code.time_bind,← show next d v =
      (d.isolate (Indexed.single v)).val from rfl,hv,ht]
    cases he : (unwind f k (frames (next d v) L)).1 with
    | none => exact ⟨rfl,by dsimp; omega⟩
    | some x => exact ⟨rfl,by dsimp; omega⟩

def charge (d : Indexed.Data V) (f : Solver V) (k : ℕ) (L : List V) :=
  cost d L + (unwind f k (frames d L)).2

theorem charge_le (d : Indexed.Data V) (f : Solver V) (k : ℕ) (L : List V) :
    charge d f k L ≤ 8*(d.restoreList f k L).time := by
  rw [charge,(restore_eq d f k L).2]
  have h := cost_le d L
  have pos : 0 < (unwind f k (frames d L)).2 := by
    cases frames d L with
    | nil => exact Nat.zero_lt_one
    | cons e rest =>
      rcases e with ⟨g,v⟩
      rw [unwind]
      exact Nat.succ_pos _
  omega

def stride (Q : ℕ) := 2*Q+1
def width (Q : ℕ) := 2*Q.log2+8

/-- Enough room after an existing quadratic allocation. The fixed
stride is chosen from the root size and works even for an empty list. -/
theorem room {Q n : ℕ} (hq : 0 < Q) (hn : n ≤ Q) (hb : b ≤ 48*(Q*Q)) :
    Fits (width Q) (b+(n+1)*stride Q) := by
  have h : Q < 2^(Q.log2+1) := (Nat.log2_lt hq.ne').mp (Nat.lt_succ_self _)
  have hh := Nat.mul_self_le_mul_self h.le
  have hlen : (n+1)*stride Q ≤ 6*(Q*Q) := by
    calc
      _ ≤ (2*Q)*(3*Q) := Nat.mul_le_mul (by omega) (by unfold stride; omega)
      _ = _ := by ring
  rw [Fits,width,show 2*Q.log2+8 = (Q.log2+1)+(Q.log2+1)+6 by omega,pow_add,pow_add]
  have hpos : 0 < Q*Q := Nat.mul_pos hq hq
  omega

omit [DecidableEq V] in
theorem room_list {Q : ℕ} (A : Indexed.Mask V) (hq : d.vol ≤ Q)
    (hb : b ≤ 48*(Q*Q)) :
    2*d.es.length+1 ≤ stride Q ∧
      Fits (width Q) (b+((d.list A).val.length+1)*stride Q) := by
  unfold Indexed.Data.vol at hq
  refine ⟨by unfold stride; omega,room (by omega) ?_ hb⟩
  rw [Indexed.Data.val_list]
  exact (List.length_filter_le _ _).trans (by omega)

omit [DecidableEq V] in
theorem bounded {n u : ℕ} {z : State 11} (hm : ∀ a, Fits w (M a))
    (hp : p+n ≤ b) (hc : 1 ≤ C) (hw : Fits w (b+(n+1)*C))
    (hr : Runs w program ⟨0,(entry M p n b C).data⟩ z u) :
    z.data.Bounded w := by
  have := Nat.le_mul_of_pos_left C (show 0 < n+1 by omega)
  apply hr.bounded
  refine ⟨?_,hm⟩
  intro r
  fin_cases r <;> apply hw.of_le <;> simp [entry,Bank.data] <;> omega

theorem Descent.fits (h : Descent w M N key d L p b C) (hm : ∀ a, Fits w (M a))
    (hp : p+L.length ≤ b) (hc : 1 ≤ C) (hw : Fits w (b+(L.length+1)*C)) :
    ∀ a, Fits w (N a) := by
  obtain ⟨z,t,hr,_,rfl,_⟩ := h.trace
  exact (bounded hm hp hc hw hr).2

/-- The executable fuel bound uses only the initial lengths. -/
theorem Descent.run_length (h : Descent w M N key d L p b C) :
    ∃ t ≤ cost d L, run w program (L.length*(12*d.es.length+10)+2)
      ⟨0,(entry M p L.length b C).data⟩ = some (b+L.length*C,t) := by
  obtain ⟨t,ht,hr⟩ := h.halt
  exact ⟨t,ht,run_mono hr (cost_length d L)⟩

/-- All budgets use exactly the same saved graphs. A later trial runs
only after all smaller budgets have failed. The frames are read-only. -/
def trials (f : Solver V) (F : List (Indexed.Data V × V)) :
    ℕ → Option (Indexed.Mask V) × ℕ
  | 0 => unwind f 0 F
  | j+1 =>
    let a := trials f F j
    match a.1 with
    | none =>
      let z := unwind f (j+1) F
      (z.1,a.2+z.2+1)
    | some x => (some x,a.2+2)

theorem trials_eq (d : Indexed.Data V) (f : Solver V) (L : List V) (k : ℕ) :
    (d.tryBudgets f L k).val = (trials f (frames d L) k).1 ∧
    cost d L + (trials f (frames d L) k).2 ≤ 8*(d.tryBudgets f L k).time := by
  induction k with
  | zero =>
    rw [Indexed.Data.tryBudgets,trials]
    exact ⟨(restore_eq d f 0 L).1,charge_le d f 0 L⟩
  | succ j ih =>
    rw [Indexed.Data.tryBudgets,trials]
    simp only [Indexed.Code.val_bind,Indexed.Code.time_bind,ih.1]
    have ht := ih.2
    cases he : (trials f (frames d L) j).1 with
    | none =>
      have hc := charge_le d f (j+1) L
      unfold charge at hc
      exact ⟨(restore_eq d f (j+1) L).1,by dsimp; omega⟩
    | some x =>
      exact ⟨rfl,by simp only [Indexed.Code.time_pure]; omega⟩

def restoreCharge (d : Indexed.Data V) (f : Solver V) (W : Indexed.Mask V) (k : ℕ) :=
  let L := (d.list W).val
  (d.list W).time + (cost d L + (trials f (frames d L) k).2) + 1

theorem restore_val (d : Indexed.Data V) (f : Solver V) (W : Indexed.Mask V) (k : ℕ) :
    (d.restore f W k).val = (trials f (frames d (d.list W).val) k).1 := by
  rw [Indexed.Data.restore,Indexed.Code.val_bind,(trials_eq d f _ k).1]

theorem restoreCharge_le (d : Indexed.Data V) (f : Solver V) (W : Indexed.Mask V) (k : ℕ) :
    restoreCharge d f W k ≤ 8*(d.restore f W k).time := by
  have ht := (trials_eq d f (d.list W).val k).2
  rw [Indexed.Data.restore,Indexed.Code.time_bind]
  dsimp only [restoreCharge]
  omega

/-- One run of the fixed program with the list computed by restore.
List generation and the reverse calls remain indexed computations. -/
theorem execute_restore (f : Solver V) (W : Indexed.Mask V) (k : ℕ) (Q : ℕ)
    (hk : Function.Injective key) (hq : d.vol ≤ Q)
    (hp : p+(d.list W).val.length ≤ b) (hb : b ≤ 48*(Q*Q))
    (hl : Block.HoldsList p ((d.list W).val.map key) M)
    (hd : Block.HoldsList b (slot key d b) M) :
    let L := (d.list W).val
    let z := trials f (frames d L) k
    ∃ N t, Descent (width Q) M N key d L p b (stride Q) ∧
      run (width Q) program (L.length*(12*d.es.length+10)+2)
        ⟨0,(entry M p L.length b (stride Q)).data⟩ = some (b+L.length*stride Q,t) ∧
      (d.restore f W k).val = z.1 ∧
      (d.list W).time + (t+z.2) + 1 ≤ 8*(d.restore f W k).time := by
  obtain ⟨hc,hw⟩ := room_list W hq hb
  obtain ⟨N,hs⟩ := execute _ hk hp hl hc hw hd
  obtain ⟨t,ht,hr⟩ := hs.run_length
  exact ⟨N,t,hs,hr,restore_val d f W k,
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right ht _) _) _).trans
      (restoreCharge_le d f W k)⟩

end DFVS.Flat.Isolate
