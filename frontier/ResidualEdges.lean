import NetLayout
import DFVS.RamSccRows

/-!
# Unpacking residual arcs in wire order

The two input cursors read a triple and a flow word per wire. A
usable orientation contributes its two endpoints to a compact output
array. A wire can contribute neither, either, or both orientations.
-/
namespace DFVS.Flat.ResidualEdges
open Cslib.WordRAM
open Induce (Mem words Writes storePair)
open Slots (Words WritesIn)

variable {V E : Type} {key : V → ℕ} {g : Flow.Network V E} {f : E → ℕ} {L : List E}

def orientations (g : Flow.Network V E) (f : E → ℕ) (e : E) : List (V × V) :=
  (if f e < g.cap e then [(g.tail e,g.head e)] else []) ++
  (if 0 < f e then [(g.head e,g.tail e)] else [])

def edges (g : Flow.Network V E) (f : E → ℕ) (L : List E) :=
  L.flatMap (orientations g f)

theorem length_le (g : Flow.Network V E) (f : E → ℕ) (L : List E) :
    (edges g f L).length ≤ 2*L.length := by
  induction L with
  | nil => simp [edges]
  | cons e L ih =>
    have h : (orientations g f e).length ≤ 2 := by
      unfold orientations
      split_ifs <;> simp
    change ((orientations g f e) ++ edges g f L).length ≤ _
    rw [List.length_append,List.length_cons]
    omega

theorem fold [DecidableEq V] (g : Flow.Network V E) (f : E → ℕ) (L : List E)
    (r : RamScc.Tables V) :
    (edges g f L).foldl (fun t p => RamScc.emit t p.1 p.2) r =
      L.foldl (RamScc.load g f) r := by
  induction L generalizing r with
  | nil => rfl
  | cons e L ih =>
    change (orientations g f e ++ edges g f L).foldl _ _ = _
    rw [List.foldl_append,ih,List.foldl_cons]
    dsimp only [orientations,RamScc.load]
    split_ifs <;> rfl

theorem tables [DecidableEq V] (g : Flow.Network V E) (f : E → ℕ) (L : List E) :
    (edges g f L).foldl (fun t p => RamScc.emit t p.1 p.2) (RamScc.empty V) =
      RamScc.tables g f L := fold g f L _

/-- Register 0 stays zero. Register 1 is set to one after the end test,
so an empty run does not require the number one to fit. Registers 2 and
3 delimit the wire stream, 4 and 5 are the flow and output cursors.
Registers 6 through 9 hold the current tail, head, capacity and flow. -/
def program : Program .standard 10 := [
  .branch (.eq 2 3) 22, .op (.const 1 1),
  .op (.load 6 2), .op (.bin .add 2 2 1),
  .op (.load 7 2), .op (.bin .add 2 2 1),
  .op (.load 8 2), .op (.bin .add 2 2 1),
  .op (.load 9 4), .op (.bin .add 4 4 1),
  .branch (.lt 9 8) 12, .jump 16,
  .op (.store 5 6), .op (.bin .add 5 5 1), .op (.store 5 7), .op (.bin .add 5 5 1),
  .branch (.eq 9 0) 0,
  .op (.store 5 7), .op (.bin .add 5 5 1), .op (.store 5 6), .op (.bin .add 5 5 1),
  .jump 0, .halt 5]

theorem fixed : program.length = 23 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  l : ℕ
  j : ℕ
  one : ℕ
  u : ℕ
  v : ℕ
  cap : ℕ
  flow : ℕ

def Bank.data (x : Bank) : Data 10 :=
  ⟨![0,x.one,x.i,x.e,x.l,x.j,x.u,x.v,x.cap,x.flow],x.mem⟩

private def Bank.put (x : Bank) (a : Fin 10) (v : ℕ) :=
  match a.val with
  | 1 => {x with one := v}
  | 2 => {x with i := v}
  | 4 => {x with l := v}
  | 5 => {x with j := v}
  | 6 => {x with u := v}
  | 7 => {x with v := v}
  | 8 => {x with cap := v}
  | 9 => {x with flow := v}
  | _ => x

private theorem Bank.set (x : Bank) (a : Fin 10) (v : ℕ)
    (ha : a.val ≠ 0 ∧ a.val ≠ 3) : x.data.set a v = (x.put a v).data := by
  apply Data.ext
  · funext z
    fin_cases a <;> first | (exfalso; exact (by decide : ¬ _) ha) | (fin_cases z <;> rfl)
  · fin_cases a <;> rfl

abbrev Run (w p : ℕ) (x : Bank) (q : ℕ) (y : Bank) (t : ℕ) :=
  Runs w program ⟨p,x.data⟩ ⟨q,y.data⟩ t

variable {w p q t i c e l j b u v h r z fbase : ℕ} {x y : Bank} {M N : Mem}

private theorem load (a d : Fin 10) (v : ℕ) (hp : program[p]? = some (.op (.load a d)))
    (ha : a.val ≠ 0 ∧ a.val ≠ 3) (hv : x.mem (x.data.regs d) = v)
    (go : Run w (p+1) (x.put a v) q y t) : Run w p x q y (t+1) := by
  refine go.head _ _ _ _ (step_op (s := ⟨p,x.data⟩) hp ?_)
  rw [Op.eval_load,Bank.set _ _ _ ha,← hv]
  rfl

private theorem inc (a : Fin 10) (v : ℕ) (hp : program[p]? = some (.op (.bin .add a a 1)))
    (ha : a.val ≠ 0 ∧ a.val ≠ 3) (hv : x.data.regs a + x.data.regs 1 = v)
    (hw : Fits w v) (go : Run w (p+1) (x.put a v) q y t) : Run w p x q y (t+1) := by
  refine go.head _ _ _ _ (step_op (s := ⟨p,x.data⟩) hp ?_)
  change x.data.put w a (x.data.regs a + x.data.regs 1) = _
  rw [hv,Data.put_of_fits hw,Bank.set _ _ _ ha]

private theorem store (a : Fin 10) (hp : program[p]? = some (.op (.store 5 a)))
    (hv : x.data.regs a = v)
    (go : Run w (p+1) {x with mem := Function.update x.mem x.j v} q y t) :
    Run w p x q y (t+1) := by
  subst v
  exact go.head _ _ _ _ (step_op (s := ⟨p,x.data⟩) hp rfl)

private theorem fetch (hi : x.i+3 ≤ x.e) (hw : Fits w x.e) (hl : Fits w (x.l+1))
    (hu : x.mem x.i = u) (hv : x.mem (x.i+1) = v) (hc : x.mem (x.i+2) = h)
    (hf : x.mem x.l = r) :
    Run w 0 x 10 ⟨x.mem,x.i+3,x.e,x.l+1,x.j,1,u,v,h,r⟩ 10 := by
  have start : Next w program ⟨0,x.data⟩ ⟨1,x.data⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 22) rfl,
      if_neg (show ¬(Cond.eq 2 3).Holds x.data from show x.i ≠ x.e by omega)]
  have one : Next w program ⟨1,x.data⟩ ⟨2,(x.put 1 1).data⟩ := by
    refine step_op (s := ⟨1,x.data⟩) (o := .const 1 1) rfl ?_
    rw [Op.eval_const,Data.put_of_fits (hw.of_le (show 1 ≤ x.e by omega)),Bank.set _ _ _ (by decide)]
  refine Relation.RelatesInSteps.head _ _ _ _ start (.head _ _ _ _ one ?_)
  refine load 6 2 u rfl (by decide) hu ?_
  refine inc 2 (x.i+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 7 2 v rfl (by decide) hv ?_
  refine inc 2 (x.i+2) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 8 2 h rfl (by decide) hc ?_
  refine inc 2 (x.i+3) rfl (by decide) rfl (hw.of_le hi) ?_
  refine load 9 4 r rfl (by decide) hf ?_
  exact inc 4 (x.l+1) rfl (by decide) rfl hl (.refl _)

private theorem pair (M : Mem) (i u v : ℕ) : Writes M i [u,v] (storePair M i u v) := by
  constructor
  · rw [Block.holdsList_cons_iff,Block.holdsList_cons_iff]
    simp [storePair,Block.holdsList_nil]
  intro z hz
  change z < i ∨ i+2 ≤ z at hz
  rw [storePair,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

private theorem blank (M : Mem) (j : ℕ) : Writes M j [] M :=
  ⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩

private theorem forward (hw : Fits w (j+2)) (M : Mem) (i e l u v h r : ℕ) :
    let xs := if r < h then [u,v] else []
    ∃ P t, t ≤ 5 ∧ Writes M j xs P ∧ Run w 10 ⟨M,i,e,l,j,1,u,v,h,r⟩
      16 ⟨P,i,e,l,j+xs.length,1,u,v,h,r⟩ t := by
  let x : Bank := ⟨M,i,e,l,j,1,u,v,h,r⟩
  by_cases a : r < h
  · have go : Next w program ⟨10,x.data⟩ ⟨12,x.data⟩ := by
      unfold Next
      rw [step_branch (c := .lt 9 8) (t := 12) rfl,if_pos (show (Cond.lt 9 8).Holds x.data from a)]
    rw [if_pos a]
    refine ⟨_,5,le_rfl,pair M j u v,.head _ _ _ _ go ?_⟩
    refine store 6 rfl (v := u) rfl ?_
    refine inc 5 (j+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
    refine store 7 rfl (v := v) rfl ?_
    exact inc 5 (j+2) rfl (by decide) rfl hw (.refl _)
  have go : Next w program ⟨10,x.data⟩ ⟨11,x.data⟩ := by
    unfold Next
    rw [step_branch (c := .lt 9 8) (t := 12) rfl,if_neg (show ¬(Cond.lt 9 8).Holds x.data from a)]
  have jump : Next w program ⟨11,x.data⟩ ⟨16,x.data⟩ :=
    step_jump (s := ⟨11,x.data⟩) (t := 16) rfl
  rw [if_neg a]
  exact ⟨M,2,by decide,blank M j,.head _ _ _ _ go (.single jump)⟩

private theorem backward (hw : Fits w (j+2)) (M : Mem) (i e l u v h r : ℕ) :
    let xs := if 0 < r then [v,u] else []
    ∃ P t, t ≤ 6 ∧ Writes M j xs P ∧ Run w 16 ⟨M,i,e,l,j,1,u,v,h,r⟩
      0 ⟨P,i,e,l,j+xs.length,1,u,v,h,r⟩ t := by
  let x : Bank := ⟨M,i,e,l,j,1,u,v,h,r⟩
  by_cases a : 0 < r
  · have go : Next w program ⟨16,x.data⟩ ⟨17,x.data⟩ := by
      unfold Next
      rw [step_branch (c := .eq 9 0) (t := 0) rfl,
        if_neg (show ¬(Cond.eq 9 0).Holds x.data from a.ne')]
    rw [if_pos a]
    refine ⟨_,6,le_rfl,pair M j v u,.head _ _ _ _ go ?_⟩
    refine store 7 rfl (v := v) rfl ?_
    refine inc 5 (j+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
    refine store 6 rfl (v := u) rfl ?_
    refine inc 5 (j+2) rfl (by decide) rfl hw ?_
    exact .single (step_jump (t := 0) rfl)
  have go : Next w program ⟨16,x.data⟩ ⟨0,x.data⟩ := by
    unfold Next
    rw [step_branch (c := .eq 9 0) (t := 0) rfl,
      if_pos (show (Cond.eq 9 0).Holds x.data from show r = 0 by omega)]
  rw [if_neg a]
  exact ⟨M,1,by decide,blank M j,.single go⟩

private theorem wire (hw : Fits w (j+4)) (M : Mem) (i e l : ℕ)
    (g : Flow.Network V E) (key : V → ℕ) (f : E → ℕ) (z : E) :
    let u := key (g.tail z)
    let v := key (g.head z)
    let xs := words key (orientations g f z)
    ∃ P t, t ≤ 11 ∧ Writes M j xs P ∧ Run w 10 ⟨M,i,e,l,j,1,u,v,g.cap z,f z⟩
      0 ⟨P,i,e,l,j+xs.length,1,u,v,g.cap z,f z⟩ t := by
  intro u v xs
  let A := if f z < g.cap z then [u,v] else []
  let B := if 0 < f z then [v,u] else []
  have hl : A.length ≤ 2 := by unfold A; split <;> simp
  have eq : xs = A ++ B := by
    unfold xs orientations A B
    split_ifs <;> rfl
  obtain ⟨T,t,lt,fr,go⟩ :=
    forward (hw.of_le (show j+2 ≤ j+4 by omega)) M i e l u v (g.cap z) (f z)
  obtain ⟨P,s,ls,bk,ret⟩ :=
    backward (hw.of_le (show j+A.length+2 ≤ j+4 by omega)) T i e l u v (g.cap z) (f z)
  rw [eq,List.length_append,← Nat.add_assoc]
  exact ⟨P,t+s,by omega,fr.append bk,go.trans ret⟩

private theorem packed (a b : List (V × V)) :
    words key (a++b) = words key a ++ words key b := by
  induction a with
  | nil => rfl
  | cons p a ih => simp [words,ih]

private theorem scan (L : List E) (x : Bank)
    (hs : Block.HoldsList x.i (L.flatMap (NetLayout.record key g)) x.mem)
    (hf : Block.HoldsList x.l (L.map f) x.mem)
    (he : x.i+3*L.length = x.e) (ls : x.e ≤ x.j) (lf : x.l+L.length ≤ x.j)
    (hw : Fits w (x.j+4*L.length)) :
    ∃ y t, t ≤ 21*L.length ∧ Writes x.mem x.j (words key (edges g f L)) y.mem ∧
      Run w 0 x 0 y t ∧ y.i = y.e ∧ y.j = x.j+(words key (edges g f L)).length := by
  induction L generalizing x with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at he
    exact ⟨x,0,Nat.zero_le _,blank _ _,.refl _,he,rfl⟩
  | cons z L ih =>
    rw [List.length_cons,Nat.mul_succ] at he hw
    rw [List.length_cons] at lf
    obtain ⟨hu,hv,hc,tail⟩ :=
      (Block.holdsList_cons_iff.mp hs).imp_right fun hh =>
        (Block.holdsList_cons_iff.mp hh).imp_right Block.holdsList_cons_iff.mp
    change Block.HoldsList (x.i+3) (L.flatMap (NetLayout.record key g)) x.mem at tail
    obtain ⟨hr,rest⟩ := Block.holdsList_cons_iff.mp hf
    have load₁ := fetch (x := x) (by omega) (hw.of_le (by omega))
      (hw.of_le (by omega)) hu hv hc hr
    obtain ⟨P,t,ht,write,run⟩ :=
      wire (hw.of_le (show x.j+4 ≤ _ by omega)) x.mem (x.i+3) x.e (x.l+1) g key f z
    let xs := words key (orientations g f z)
    have hx : xs.length ≤ 4 := by
      unfold xs
      rw [Induce.length_words]
      unfold orientations
      split_ifs <;> simp
    let X : Bank := ⟨P,x.i+3,x.e,x.l+1,x.j+xs.length,1,key (g.tail z),key (g.head z),g.cap z,f z⟩
    have input : Block.HoldsList X.i (L.flatMap (NetLayout.record key g)) P := by
      apply Block.HoldsList.frame tail
      intro p _ h
      rw [NetLayout.length] at h
      exact write.away _ (.inl (by omega))
    have flow : Block.HoldsList X.l (L.map f) P := by
      apply Block.HoldsList.frame rest
      intro p _ h
      rw [List.length_map] at h
      exact write.away _ (.inl (by omega))
    obtain ⟨y,s,hs',out,next,eq,ptr⟩ := ih X input flow
      (by dsimp [X]; omega) (by dsimp [X]; omega) (by dsimp [X]; omega)
      (hw.of_le (by dsimp [X]; omega))
    have drop : words key (edges g f (z::L)) = xs ++ words key (edges g f L) :=
      packed (orientations g f z) (edges g f L)
    rw [drop,List.length_cons,List.length_append,← Nat.add_assoc]
    exact ⟨y,10+t+s,by omega,write.append out,(load₁.trans run).trans next,eq,ptr⟩

def entry (M : Mem) (c fbase b k : ℕ) : State 10 :=
  ⟨0,(⟨M,c,c+3*k,fbase,b,0,0,0,0,0⟩ : Bank).data⟩

def cost (L : List E) := 21*L.length+2

theorem cost_le (L : List E) : cost L ≤ 32*L.length+4 := by
  unfold cost
  omega

structure Built (w c fbase b : ℕ) (M N : Mem) (key : V → ℕ) (g : Flow.Network V E)
    (f : E → ℕ) (L : List E) : Prop where
  words : Words w N
  frame : WritesIn M N b (b+4*L.length)
  edges : Block.HoldsList b (Induce.words key (ResidualEdges.edges g f L)) N
  written : Writes M b (Induce.words key (ResidualEdges.edges g f L)) N
  start : (entry M c fbase b L.length).data.Bounded w
  trace : ∃ s t, t+1 ≤ cost L ∧ Runs w program (entry M c fbase b L.length) s t ∧
    s.data.mem = N ∧ step w program s = .halt (b+2*(ResidualEdges.edges g f L).length)

theorem Built.halt (h : Built w c fbase b M N key g f L) :
    ∃ t ≤ cost L, run w program (cost L) (entry M c fbase b L.length) =
      some (b+2*(ResidualEdges.edges g f L).length,t) := by
  obtain ⟨s,t,ht,r,_,stop⟩ := h.trace
  exact ⟨t+1,ht,run_mono (Executes.of_runs r (Executes.halt stop)).run_eq ht⟩

theorem Built.bounded (h : Built w c fbase b M N key g f L) {s : State 10}
    (hr : Runs w program (entry M c fbase b L.length) s t) : s.data.Bounded w :=
  hr.bounded h.start

/-- In particular, the output may immediately follow the diagonal
records of a node array. Both blocks then form the input to a row scan. -/
theorem Built.append (h : Built w c fbase b M N key g f L) {xs : List ℕ}
    (pre : Block.HoldsList i xs M) (endp : i+xs.length = b) :
    Block.HoldsList i (xs ++ Induce.words key (ResidualEdges.edges g f L)) N := by
  subst b
  exact (pre.frame (mem' := N) (fun z _ hz => h.frame z (.inl hz))).append h.edges

theorem execute (hm : Words w M)
    (hs : Block.HoldsList c (L.flatMap (NetLayout.record key g)) M)
    (hf : Block.HoldsList fbase (L.map f) M)
    (ls : c+3*L.length ≤ b) (lf : fbase+L.length ≤ b) (hw : Fits w (b+4*L.length)) :
    ∃ N, Built w c fbase b M N key g f L := by
  have init : (entry M c fbase b L.length).data.Bounded w := by
    refine ⟨?_,hm⟩
    intro j
    fin_cases j <;> apply hw.of_le <;> simp [entry,Bank.data] <;> omega
  let X : Bank := ⟨M,c,c+3*L.length,fbase,b,0,0,0,0,0⟩
  obtain ⟨Y,t,ht,wr,go,eq,ptr⟩ := scan L X hs hf rfl ls lf hw
  have stop : Next w program ⟨0,Y.data⟩ ⟨22,Y.data⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 22) rfl,
      if_pos (show (Cond.eq 2 3).Holds Y.data from eq)]
  have trace : Runs w program (entry M c fbase b L.length) ⟨22,Y.data⟩ (t+1) :=
    .tail _ _ _ _ go stop
  refine ⟨Y.mem,(trace.bounded init).2,?_,wr.held,wr,init,_,_,by unfold cost; omega,trace,rfl,?_⟩
  · intro i hi
    have hl := length_le g f L
    apply wr.away
    rw [Induce.length_words]
    dsimp [X]
    omega
  · rw [Induce.length_words] at ptr
    change Y.j = b+2*(edges g f L).length at ptr
    rw [← ptr]
    exact step_halt (s := ⟨22,Y.data⟩) (i := 5) rfl

end DFVS.Flat.ResidualEdges
