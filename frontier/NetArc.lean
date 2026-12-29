import Slots

/-!
# Directed arc records for a split network

The source interval is the arc part of the graph at 8q. Each two-word
pair becomes a three-word wire record, in order, in disjoint memory.
-/
namespace DFVS.Flat.NetArc
open Cslib.WordRAM
open Induce (Mem Writes)
open Slots (Words GraphAt WritesIn)

variable {V : Type} {a : V → ℕ} {d : Indexed.Data V}
  {M N : Mem} {w q i e j p c x y t : ℕ}

def records (q : ℕ) (a : V → ℕ) (p : ℕ) (e : V × V) : List ℕ :=
  [a e.1, q+a e.2, p+1]

theorem length_records (q : ℕ) (a : V → ℕ) (p : ℕ) (es : List (V × V)) :
    (es.flatMap (records q a p)).length = 3*es.length := by
  induction es with
  | nil => rfl
  | cons z es ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 3 + 3*es.length = _
    omega

/-- Register 0 holds one. Registers 1, 2 and 3 are the source cursor,
source limit and destination cursor. Register 4 holds the offset and
register 5 is incremented once, before the loop. -/
def program : Program .standard 8 := [
  .op (.bin .add 5 5 0),
  .branch (.eq 1 2) 14,
  .op (.load 6 1), .op (.bin .add 1 1 0),
  .op (.load 7 1), .op (.bin .add 1 1 0),
  .op (.bin .add 7 4 7),
  .op (.store 3 6), .op (.bin .add 3 3 0),
  .op (.store 3 7), .op (.bin .add 3 3 0),
  .op (.store 3 5), .op (.bin .add 3 3 0),
  .jump 1, .halt 3]

theorem fixed : program.length = 15 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  j : ℕ
  q : ℕ
  cap : ℕ
  x : ℕ
  y : ℕ

def Bank.data (b : Bank) : Data 8 :=
  ⟨![1,b.i,b.e,b.j,b.q,b.cap,b.x,b.y],b.mem⟩

def first (q : ℕ) (d : Indexed.Data V) := 8*q+2*d.vs.length
def limit (q : ℕ) (d : Indexed.Data V) := first q d+2*d.es.length

def entry (M : Mem) (q c : ℕ) (d : Indexed.Data V) (p : ℕ) : Bank :=
  ⟨M,first q d,limit q d,c,q,p,0,0⟩

def finish (N : Mem) (q c : ℕ) (d : Indexed.Data V) (p x y : ℕ) : Bank :=
  ⟨N,limit q d,limit q d,c+3*d.es.length,q,p+1,x,y⟩

abbrev Run (w pc : ℕ) (s : Bank) (pc' : ℕ) (s' : Bank) (t : ℕ) :=
  Runs w program ⟨pc,s.data⟩ ⟨pc',s'.data⟩ t

private def Bank.put (b : Bank) (r : Fin 8) (v : ℕ) : Bank :=
  match r.val with
  | 1 => {b with i := v}
  | 3 => {b with j := v}
  | 5 => {b with cap := v}
  | 6 => {b with x := v}
  | 7 => {b with y := v}
  | _ => b

private theorem Bank.set (b : Bank) (r : Fin 8) (v : ℕ)
    (h : r.val = 1 ∨ r.val = 3 ∨ 5 ≤ r.val) :
    b.data.set r v = (b.put r v).data := by
  apply Data.ext
  · funext u
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) h) | (fin_cases u <;> rfl)
  · fin_cases r <;> rfl

variable {s s' : Bank} {pc pc' : ℕ}

private theorem add (r a b : Fin 8) (v : ℕ)
    (op : program[pc]? = some (.op (.bin .add r a b)))
    (hr : r.val = 1 ∨ r.val = 3 ∨ 5 ≤ r.val)
    (hv : s.data.regs a + s.data.regs b = v) (hw : Fits w v)
    (rest : Run w (pc+1) (s.put r v) pc' s' t) : Run w pc s pc' s' (t+1) := by
  refine rest.head _ _ _ _ (step_op (s := ⟨pc,s.data⟩) op ?_)
  change Data.put w s.data r (s.data.regs a + s.data.regs b) = _
  rw [hv,Data.put_of_fits hw,Bank.set _ _ _ hr]

private theorem load (r : Fin 8) (v : ℕ)
    (op : program[pc]? = some (.op (.load r 1))) (hr : 5 ≤ r.val)
    (hv : s.mem s.i = v) (rest : Run w (pc+1) (s.put r v) pc' s' t) :
    Run w pc s pc' s' (t+1) := by
  refine rest.head _ _ _ _ (step_op (s := ⟨pc,s.data⟩) op ?_)
  change some (s.data.set r (s.mem s.i)) = _
  rw [hv,Bank.set _ _ _ (.inr (.inr hr))]

private theorem save (r : Fin 8) (j v : ℕ) (op : program[pc]? = some (.op (.store 3 r)))
    (hj : s.j = j) (hv : s.data.regs r = v)
    (rest : Run w (pc+1) {s with mem := Function.update s.mem j v} pc' s' t) :
    Run w pc s pc' s' (t+1) := by
  subst j v
  exact rest.head _ _ _ _ (step_op (s := ⟨pc,s.data⟩) op rfl)

private def store (M : Mem) (j x y z : ℕ) :=
  Function.update (Function.update (Function.update M j x) (j+1) y) (j+2) z

private theorem emit (u v : ℕ) (hi : i+2 ≤ e) (he : Fits w e) (hj : Fits w (j+3))
    (hu : M i = u) (hv : M (i+1) = v) (hw : Fits w (q+v)) :
    Run w 1 ⟨M,i,e,j,q,p+1,x,y⟩ 1
      ⟨store M j u (q+v) (p+1),i+2,e,j+3,q,p+1,u,q+v⟩ 13 := by
  refine .head _ ⟨2,(Bank.mk M i e j q (p+1) x y).data⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 1 2) (t := 14) rfl,
      if_neg (show ¬(Cond.eq 1 2).Holds (Bank.mk M i e j q (p+1) x y).data from
        show i ≠ e by omega)]
  refine load 6 u rfl (by decide) hu ?_
  refine add 1 1 0 (i+1) rfl (by decide) rfl (he.of_le (by omega)) ?_
  refine load 7 v rfl (by decide) hv ?_
  refine add 1 1 0 (i+2) rfl (by decide) rfl (he.of_le hi) ?_
  refine add 7 4 7 (q+v) rfl (by decide) rfl hw ?_
  refine save 6 j u rfl rfl rfl ?_
  refine add 3 3 0 (j+1) rfl (by decide) rfl (hj.of_le (by omega)) ?_
  refine save 7 (j+1) (q+v) rfl rfl rfl ?_
  refine add 3 3 0 (j+2) rfl (by decide) rfl (hj.of_le (by omega)) ?_
  refine save 5 (j+2) (p+1) rfl rfl rfl ?_
  refine add 3 3 0 (j+3) rfl (by decide) rfl hj ?_
  exact .single (step_jump (t := 1) rfl)

private theorem writes (M : Mem) (j u v z : ℕ) :
    Writes M j [u,v,z] (store M j u v z) := by
  constructor
  · simp only [Block.holdsList_cons_iff,store]
    exact ⟨by simp,by simp,by simp,Block.holdsList_nil _ _⟩
  intro r hr
  change r < j ∨ j+3 ≤ r at hr
  rw [store,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

variable {es : List (V × V)}

/-- The end addresses stay fixed as two input words give three output
words. Everything remaining to be read precedes the next store. -/
private theorem loop (hn : Keys.Names a q)
    (hg : Block.HoldsList i (Induce.words a es) M)
    (hi : i+2*es.length = e) (hj : j+3*es.length = c) (he : e ≤ j)
    (hq : 2*q ≤ j) (hw : Fits w c) (p x y : ℕ) :
    ∃ N x' y', Writes M j (es.flatMap (records q a p)) N ∧
      Run w 1 ⟨M,i,e,j,q,p+1,x,y⟩ 14 ⟨N,e,e,c,q,p+1,x',y'⟩ (13*es.length+1) := by
  induction es generalizing M i j x y with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hi hj
    subst i j
    refine ⟨M,x,y,⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩,.single ?_⟩
    unfold Next
    rw [step_branch (c := .eq 1 2) (t := 14) rfl,if_pos (by rfl)]
  | cons z es ih =>
    obtain ⟨u,v⟩ := z
    simp only [List.length_cons] at hi hj ⊢
    rw [Induce.words,Block.holdsList_cons_iff,Block.holdsList_cons_iff] at hg
    obtain ⟨hu,hv,tail⟩ := hg
    have h := writes M j (a u) (q+a v) (p+1)
    have readable : Block.HoldsList (i+2) (Induce.words a es)
        (store M j (a u) (q+a v) (p+1)) := by
      apply Block.HoldsList.frame tail
      intro l _ hl
      rw [Induce.length_words] at hl
      exact h.away l (.inl (by omega))
    obtain ⟨N,x',y',hwritten,rest⟩ := ih (j := j+3) readable (by omega) (by omega)
      (by omega) (by omega) (a u) (q+a v)
    refine ⟨N,x',y',?_,?_⟩
    · rw [List.flatMap_cons]
      exact h.append hwritten
    · rw [show 13*(es.length+1)+1 = 13+(13*es.length+1) by omega]
      have hv' : Fits w (q+a v) := hw.of_le (by have := hn.lt v; omega)
      exact (emit (a u) (a v) (by omega) (hw.of_le (by omega)) (hw.of_le (by omega))
        hu hv hv').trans rest

def cost (d : Indexed.Data V) := 13*d.es.length+3

theorem cost_le (d : Indexed.Data V) : cost d ≤ 16*d.vol := by
  unfold cost Indexed.Data.vol
  omega

structure Written (w q c : ℕ) (M N : Mem) (a : V → ℕ) (d : Indexed.Data V) (p : ℕ) : Prop where
  words : Words w N
  frame : WritesIn M N c (c+3*d.es.length)
  records : Block.HoldsList c (d.es.flatMap (NetArc.records q a p)) N
  graph : GraphAt N a d (8*q)
  start : (entry M q c d p).data.Bounded w
  trace : ∃ x y, Run w 0 (entry M q c d p) 14 (finish N q c d p x y) (13*d.es.length+2)
  halt : run w program (cost d) ⟨0,(entry M q c d p).data⟩ = some (c+3*d.es.length,cost d)

theorem Written.bounded (h : Written w q c M N a d p) {s : State 8}
    (r : Runs w program ⟨0,(entry M q c d p).data⟩ s t) :
    s.data.Bounded w := r.bounded h.start

theorem Written.written (h : Written w q c M N a d p) :
    Writes M c (d.es.flatMap (NetArc.records q a p)) N := by
  refine ⟨h.records,?_⟩
  rw [length_records]
  exact h.frame

theorem executeWide (_hd : d.Valid) (hn : Keys.Names a q) (hv : d.vol ≤ q) (hp : p ≤ 2*q)
    (hm : Words w M) (hg : GraphAt M a d (8*q)) (hc : 14*q ≤ c)
    (hw : Fits w (c+3*d.es.length)) : ∃ N, Written w q c M N a d p := by
  have arcs : Block.HoldsList (first q d) (Induce.words a d.es) M := by
    have h := (Block.holdsList_append_iff.mp hg).2
    rw [Induce.length_vertices] at h
    exact h
  have le : limit q d ≤ c := by unfold limit first; unfold Indexed.Data.vol at hv; omega
  have inc : Fits w (p+1) := hw.of_le (by unfold Indexed.Data.vol at hv; omega)
  have hb : (entry M q c d p).data.Bounded w := by
    refine ⟨?_,hm⟩
    have h₀ : Fits w 1 := inc.of_le (by omega)
    have h₁ : Fits w (first q d) := hw.of_le (by unfold limit at le; omega)
    have h₂ : Fits w (limit q d) := hw.of_le (by omega)
    have h₃ : Fits w c := hw.of_le (by omega)
    have h₄ : Fits w q := hw.of_le (by omega)
    have h₅ : Fits w p := inc.of_le (by omega)
    intro r
    fin_cases r <;> first | exact fits_zero _ | exact h₀ | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅
  obtain ⟨N,x,y,out,rest⟩ := loop hn arcs (e := limit q d) rfl rfl le (by omega) hw p 0 0
  have trace : Run w 0 (entry M q c d p) 14 (finish N q c d p x y) (13*d.es.length+2) :=
    add 5 5 0 (p+1) rfl (by decide) rfl inc rest
  have halt : step w program ⟨14,(finish N q c d p x y).data⟩ = .halt (c+3*d.es.length) :=
    step_halt (s := ⟨14,(finish N q c d p x y).data⟩) (i := 3) rfl
  have frame : WritesIn M N c (c+3*d.es.length) := by
    have h := out.away
    rw [length_records] at h
    exact h
  refine ⟨N,(trace.bounded hb).2,frame,out.held,?_,hb,⟨x,y,trace⟩,
    (Executes.of_runs trace (Executes.halt halt)).run_eq⟩
  apply Block.HoldsList.frame hg
  intro z _ hl
  exact frame z (.inl (by have := Slots.length_le a d; omega))

theorem execute (_hd : d.Valid) (hn : Keys.Names a q) (hv : d.vol ≤ q) (hp : p ≤ q)
    (hm : Words w M) (hg : GraphAt M a d (8*q)) (hc : 14*q ≤ c)
    (hw : Fits w (c+3*d.es.length)) : ∃ N, Written w q c M N a d p :=
  executeWide _hd hn hv (by omega) hm hg hc hw

end DFVS.Flat.NetArc
