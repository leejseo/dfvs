import NetBuild
import DFVS.RamGraphSearch

/-!
# Wire records for the reachability network

Network keys, wire positions and the graph layout agree with the split
network. Only the wire endpoints and capacities differ. The program
reads the seed and deletion bits from banks zero and q. It emits all
four vertex wires, including the three inactive slots, and then one
wire for each stored arc.
-/
namespace DFVS.Flat.WalkBuild
open Cslib.WordRAM
open Induce (Mem Writes)
open Slots (Words GraphAt BankAt WritesIn width Keep stride)
open Indexed (Mask Code)
open NetBuild (wireBase)
open private vertexWires arcWire arcs_time from DFVS.RamNetBase

variable {V : Type} {d : Indexed.Data V} {a : V → ℕ} {S X : Mask V} {M N : Mem}
  {w q i e f c j u v x y z t pc dst : ℕ}

def vertex (q : ℕ) (a : V → ℕ) (S X : Mask V) (u : V) :=
  [2*q,a u,if S u && !X u then 1 else 0,
   2*q+1,2*q+1,0,2*q+1,2*q+1,0,2*q+1,2*q+1,0]

def arc (a : V → ℕ) (X : Mask V) (e : V × V) :=
  [a e.1,a e.2,if X e.1 || X e.2 then 0 else 1]

theorem vertex_length (q : ℕ) (a : V → ℕ) (S X : Mask V) (L : List V) :
    (L.flatMap (vertex q a S X)).length = 12*L.length := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
    exact Nat.add_comm _ _

theorem arc_length (a : V → ℕ) (X : Mask V) (L : List (V × V)) :
    (L.flatMap (arc a X)).length = 3*L.length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
    exact Nat.add_comm _ _

theorem order [Fintype V] (d : Indexed.Data V) (q : ℕ) (a : V → ℕ) (S X : Mask V) :
    d.wires.val.flatMap (NetLayout.record (NetNodes.key q a) (d.walkNet S X)) =
      d.vs.flatMap (vertex q a S X) ++ d.es.flatMap (arc a X) := by
  apply NetLayout.ordered
  · intro v; rfl
  · intro e h; rfl

/-- Registers 0 through 4 hold zero, one, q and the terminal keys.
Register 5 scans the input, 6 and 7 are the vertex and arc limits,
8 is the output cursor, and 9 through 12 hold keys and mask bits. -/
def program : Program .standard 13 := [
  -- 0. Read one key from the diagonal and compute the seed capacity.
  .branch (.eq 5 6) 33,
  .op (.load 9 5), .op (.bin .add 5 5 1), .op (.bin .add 5 5 1),
  .op (.load 11 9), .op (.bin .add 12 9 2), .op (.load 12 12),
  .op (.bin .sub 11 11 12),
  -- 8. One seed wire and three zero-capacity loops.
  .op (.store 8 3), .op (.bin .add 8 8 1), .op (.store 8 9), .op (.bin .add 8 8 1),
  .op (.store 8 11), .op (.bin .add 8 8 1),
  .op (.store 8 4), .op (.bin .add 8 8 1), .op (.store 8 4), .op (.bin .add 8 8 1),
  .op (.store 8 0), .op (.bin .add 8 8 1),
  .op (.store 8 4), .op (.bin .add 8 8 1), .op (.store 8 4), .op (.bin .add 8 8 1),
  .op (.store 8 0), .op (.bin .add 8 8 1),
  .op (.store 8 4), .op (.bin .add 8 8 1), .op (.store 8 4), .op (.bin .add 8 8 1),
  .op (.store 8 0), .op (.bin .add 8 8 1), .jump 0,
  -- 33. Read both endpoints and compute the surviving arc capacity.
  .branch (.eq 5 7) 51,
  .op (.load 9 5), .op (.bin .add 5 5 1), .op (.load 10 5), .op (.bin .add 5 5 1),
  .op (.bin .add 11 9 2), .op (.load 11 11), .op (.bin .add 12 10 2), .op (.load 12 12),
  .op (.bin .or 11 11 12), .op (.bin .sub 11 1 11),
  .op (.store 8 9), .op (.bin .add 8 8 1), .op (.store 8 10), .op (.bin .add 8 8 1),
  .op (.store 8 11), .op (.bin .add 8 8 1), .jump 33,
  .halt 8]

theorem fixed : program.length = 52 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  q : ℕ
  i : ℕ
  e : ℕ
  f : ℕ
  j : ℕ
  u : ℕ
  v : ℕ
  x : ℕ
  y : ℕ

def Bank.data (b : Bank) : Data 13 :=
  ⟨![0,1,b.q,2*b.q,2*b.q+1,b.i,b.e,b.f,b.j,b.u,b.v,b.x,b.y],b.mem⟩

def entry (M : Mem) (q c : ℕ) (d : Indexed.Data V) : Bank :=
  ⟨M,q,8*q,8*q+2*d.vs.length,8*q+2*d.vs.length+2*d.es.length,c,0,0,0,0⟩

def wireCost (d : Indexed.Data V) := 33*d.vs.length + 18*d.es.length + 3

private def Bank.put (b : Bank) (r : Fin 13) (v : ℕ) :=
  match r.val with
  | 5 => {b with i := v}
  | 8 => {b with j := v}
  | 9 => {b with u := v}
  | 10 => {b with v := v}
  | 11 => {b with x := v}
  | 12 => {b with y := v}
  | _ => b

private theorem Bank.set (b : Bank) (r : Fin 13) (v : ℕ) (hr : r.val = 5 ∨ 8 ≤ r.val) :
    b.data.set r v = (b.put r v).data := by
  apply Data.ext
  · funext s
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) hr) | (fin_cases s <;> rfl)
  · fin_cases r <;> rfl

abbrev Run (w pc : ℕ) (b : Bank) (dst : ℕ) (f : Bank) (t : ℕ) :=
  Runs w program ⟨pc,b.data⟩ ⟨dst,f.data⟩ t

variable {b h : Bank}

private theorem load (r s : Fin 13) (v : ℕ) (hp : program[pc]? = some (.op (.load r s)))
    (hr : r.val = 5 ∨ 8 ≤ r.val) (hv : b.mem (b.data.regs s) = v)
    (go : Run w (pc+1) (b.put r v) dst h t) : Run w pc b dst h (t+1) := by
  refine go.head _ _ _ _ (step_op (s := ⟨pc,b.data⟩) hp ?_)
  rw [Op.eval_load,Bank.set _ _ _ hr,← hv]; rfl

private theorem alu (op : BinOp) (r s l : Fin 13) (v : ℕ)
    (hp : program[pc]? = some (.op (.bin op r s l))) (hr : r.val = 5 ∨ 8 ≤ r.val)
    (hv : op.eval (b.data.regs s) (b.data.regs l) = v) (hw : Fits w v)
    (go : Run w (pc+1) (b.put r v) dst h t) : Run w pc b dst h (t+1) := by
  refine go.head _ _ _ _ (step_op (s := ⟨pc,b.data⟩) hp ?_)
  rw [Op.eval_bin,hv,Data.put_of_fits hw,Bank.set _ _ _ hr]

private def Bank.store (b : Bank) (v : ℕ) := {b with mem := Function.update b.mem b.j v}

private def Bank.emit (b : Bank) (v : ℕ) := {b.store v with j := b.j+1}

private theorem emit (r : Fin 13) (v : ℕ) (hs : program[pc]? = some (.op (.store 8 r)))
    (hi : program[pc+1]? = some (.op (.bin .add 8 8 1))) (hv : b.data.regs r = v)
    (hw : Fits w (b.j+1)) (go : Run w (pc+2) (b.emit v) dst h t) : Run w pc b dst h (t+2) := by
  have save : Next w program ⟨pc,b.data⟩ ⟨pc+1,(b.store v).data⟩ := by
    subst v
    exact step_op (s := ⟨pc,b.data⟩) hs rfl
  exact (alu (b := b.store v) .add 8 8 1 _ hi (by decide) rfl hw go).head _ _ _ _ save

private def triple (M : Mem) (j u v x : ℕ) :=
  Function.update (Function.update (Function.update M j u) (j+1) v) (j+2) x

private theorem written (M : Mem) (j u v x : ℕ) :
    Writes M j [u,v,x] (triple M j u v x) := by
  constructor
  · rw [Block.holdsList_cons_iff,Block.holdsList_cons_iff,Block.holdsList_cons_iff]
    simp [triple,Block.holdsList_nil]
  intro l hl
  change l < j ∨ j+3 ≤ l at hl
  rw [triple,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

private theorem seed (s r : Bool) (hi : i+2 ≤ e) (he : e ≤ j) (lo : 2*q ≤ j)
    (hk : u < q) (hw : Fits w (j+3)) (hu : M i = u)
    (hs : M u = s.toNat) (hr : M (u+q) = r.toNat) :
    Run w 0 ⟨M,q,i,e,f,j,z,v,x,y⟩ 14
      ⟨triple M j (2*q) u (if s && !r then 1 else 0),q,i+2,e,f,j+3,u,v,
        if s && !r then 1 else 0,r.toNat⟩ 14 := by
  have eq : BinOp.sub.eval s.toNat r.toNat = (if s && !r then 1 else 0) := by
    cases s <;> cases r <;> rfl
  refine Relation.RelatesInSteps.head _ ⟨1,(Bank.data ⟨M,q,i,e,f,j,z,v,x,y⟩)⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 5 6) (t := 33) rfl,if_neg (by change i ≠ e; omega)]
  refine load 9 5 u rfl (by decide) hu ?_
  refine alu .add 5 5 1 (i+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine alu .add 5 5 1 (i+2) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 11 9 s.toNat rfl (by decide) hs ?_
  refine alu .add 12 9 2 (u+q) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 12 12 r.toNat rfl (by decide) hr ?_
  refine alu .sub 11 11 12 _ rfl (by decide) eq (hw.of_le (by split <;> omega)) ?_
  refine emit 3 (2*q) rfl rfl rfl (hw.of_le (show j+1 ≤ _ by omega)) ?_
  refine emit 9 u rfl rfl rfl (hw.of_le (show j+2 ≤ _ by omega)) ?_
  exact emit 11 _ rfl rfl rfl hw (.refl _)

private theorem inactive (hw : Fits w (j+9)) :
    Run w 14 ⟨M,q,i,e,f,j,u,v,x,y⟩ 0
      ⟨triple (triple (triple M j (2*q+1) (2*q+1) 0)
        (j+3) (2*q+1) (2*q+1) 0) (j+6) (2*q+1) (2*q+1) 0,
        q,i,e,f,j+9,u,v,x,y⟩ 19 := by
  refine emit 4 (2*q+1) rfl rfl rfl (hw.of_le (show j+1 ≤ _ by omega)) ?_
  refine emit 4 (2*q+1) rfl rfl rfl (hw.of_le (show j+2 ≤ _ by omega)) ?_
  refine emit 0 0 rfl rfl rfl (hw.of_le (show j+3 ≤ _ by omega)) ?_
  refine emit 4 (2*q+1) rfl rfl rfl (hw.of_le (show j+4 ≤ _ by omega)) ?_
  refine emit 4 (2*q+1) rfl rfl rfl (hw.of_le (show j+5 ≤ _ by omega)) ?_
  refine emit 0 0 rfl rfl rfl (hw.of_le (show j+6 ≤ _ by omega)) ?_
  refine emit 4 (2*q+1) rfl rfl rfl (hw.of_le (show j+7 ≤ _ by omega)) ?_
  refine emit 4 (2*q+1) rfl rfl rfl (hw.of_le (show j+8 ≤ _ by omega)) ?_
  refine emit 0 0 rfl rfl rfl hw ?_
  exact .single (step_jump (t := 0) rfl)

private theorem edge (s r : Bool) (hi : i+2 ≤ f) (he : f ≤ j) (lo : 2*q ≤ j)
    (hk : u < q) (hl : v < q) (hw : Fits w (j+3)) (hu : M i = u) (hv : M (i+1) = v)
    (hs : M (u+q) = s.toNat) (hr : M (v+q) = r.toNat) :
    Run w 33 ⟨M,q,i,e,f,j,z,c,x,y⟩ 33
      ⟨triple M j u v (if s || r then 0 else 1),q,i+2,e,f,j+3,u,v,
        if s || r then 0 else 1,r.toNat⟩ 18 := by
  have hor : BinOp.or.eval s.toNat r.toNat = (s || r).toNat := by
    cases s <;> cases r <;> rfl
  have eq : BinOp.sub.eval 1 (s || r).toNat = (if s || r then 0 else 1) := by
    cases s <;> cases r <;> rfl
  refine Relation.RelatesInSteps.head _ ⟨34,(Bank.data ⟨M,q,i,e,f,j,z,c,x,y⟩)⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 5 7) (t := 51) rfl,if_neg (by change i ≠ f; omega)]
  refine load 9 5 u rfl (by decide) hu ?_
  refine alu .add 5 5 1 (i+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 10 5 v rfl (by decide) hv ?_
  refine alu .add 5 5 1 (i+2) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine alu .add 11 9 2 (u+q) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 11 11 s.toNat rfl (by decide) hs ?_
  refine alu .add 12 10 2 (v+q) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 12 12 r.toNat rfl (by decide) hr ?_
  refine alu .or 11 11 12 _ rfl (by decide) hor
    (hw.of_le (by cases s <;> cases r <;> simp)) ?_
  refine alu .sub 11 1 11 _ rfl (by decide) eq (hw.of_le (by split <;> omega)) ?_
  refine emit 9 u rfl rfl rfl (hw.of_le (show j+1 ≤ _ by omega)) ?_
  refine emit 10 v rfl rfl rfl (hw.of_le (show j+2 ≤ _ by omega)) ?_
  refine emit 11 _ rfl rfl rfl hw ?_
  exact .single (step_jump (t := 33) rfl)

private theorem scanVertices (hn : Keys.Names a q) (L : List V)
    (hg : Block.HoldsList i (Induce.words a (Induce.diag L)) M)
    (hs : BankAt M a S 0) (hx : BankAt M a X q) (hi : i+2*L.length = e)
    (he : e ≤ j) (lo : 2*q ≤ j) (hw : Fits w (j+12*L.length)) (u v x y : ℕ) :
    ∃ N u' v' x' y', Writes M j (L.flatMap (vertex q a S X)) N ∧
      Run w 0 ⟨M,q,i,e,f,j,u,v,x,y⟩ 33
        ⟨N,q,e,e,f,j+12*L.length,u',v',x',y'⟩ (33*L.length+1) := by
  induction L generalizing M i j u v x y with
  | nil =>
    have : i = e := by simpa using hi
    subst i
    refine ⟨M,u,v,x,y,⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩,.single ?_⟩
    unfold Next
    rw [step_branch (c := .eq 5 6) (t := 33) rfl,if_pos (by rfl)]
    rfl
  | cons l L ih =>
    obtain ⟨hl,_,tail⟩ :=
      (Block.holdsList_cons_iff.mp hg).imp_right Block.holdsList_cons_iff.mp
    rw [List.length_cons] at hi hw
    have first := seed (z := u) (v := v) (x := x) (y := y) (f := f)
      (S l) (X l) (by omega) he lo (hn.lt l) (hw.of_le (by omega)) hl (hs l) (hx l)
    have step := first.trans (inactive (hw.of_le (by omega)))
    have writes : ∃ P, Writes M j (vertex q a S X l) P ∧
        Run w 0 ⟨M,q,i,e,f,j,u,v,x,y⟩ 0
          ⟨P,q,i+2,e,f,j+12,a l,v,if S l && !X l then 1 else 0,(X l).toNat⟩ 33 := by
      have h := written M j (2*q) (a l) (if S l && !X l then 1 else 0)
      have h' := h.append (written _ _ (2*q+1) (2*q+1) 0)
      have h'' := h'.append (written _ _ (2*q+1) (2*q+1) 0)
      exact ⟨_,h''.append (written _ _ (2*q+1) (2*q+1) 0),step⟩
    obtain ⟨P,fr,go⟩ := writes
    have rest : Block.HoldsList (i+2) (Induce.words a (Induce.diag L)) P := by
      apply tail.frame
      intro l _ h
      rw [Induce.length_words,List.length_map] at h
      exact fr.away l (.inl (by omega))
    have hs' := hs.frame hn.lt (N := P) (fun z _ h => fr.away z (.inl (by omega)))
    have hx' := hx.frame hn.lt (N := P) (fun z _ h => fr.away z (.inl (by omega)))
    obtain ⟨N,u',v',x',y',out,r⟩ := ih (j := j+12) rest hs' hx' (by omega) (by omega)
      (by omega) (hw.of_le (by omega)) (a l) v (if S l && !X l then 1 else 0) (X l).toNat
    refine ⟨N,u',v',x',y',fr.append out,?_⟩
    rw [List.length_cons,show j+12*(L.length+1) = j+12+12*L.length by omega,
      show 33*(L.length+1)+1 = 33+(33*L.length+1) by omega]
    exact go.trans r

private theorem scanArcs (hn : Keys.Names a q) (L : List (V × V))
    (hg : Block.HoldsList i (Induce.words a L) M)
    (hx : BankAt M a X q) (hi : i+2*L.length = f)
    (he : f ≤ j) (lo : 2*q ≤ j) (hw : Fits w (j+3*L.length)) (u v x y : ℕ) :
    ∃ N u' v' x' y', Writes M j (L.flatMap (arc a X)) N ∧
      Run w 33 ⟨M,q,i,e,f,j,u,v,x,y⟩ 51
        ⟨N,q,f,e,f,j+3*L.length,u',v',x',y'⟩ (18*L.length+1) := by
  induction L generalizing M i j u v x y with
  | nil =>
    have : i = f := by simpa using hi
    subst i
    refine ⟨M,u,v,x,y,⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩,.single ?_⟩
    unfold Next
    rw [step_branch (c := .eq 5 7) (t := 51) rfl,if_pos (by rfl)]
    rfl
  | cons z L ih =>
    obtain ⟨l,r⟩ := z
    obtain ⟨hl,hr,tail⟩ :=
      (Block.holdsList_cons_iff.mp hg).imp_right Block.holdsList_cons_iff.mp
    rw [List.length_cons] at hi hw
    have step := edge (z := u) (c := v) (x := x) (y := y) (e := e)
      (X l) (X r) (by omega) he lo (hn.lt l) (hn.lt r) (hw.of_le (by omega))
      hl hr (hx l) (hx r)
    let P := triple M j (a l) (a r) (if X l || X r then 0 else 1)
    have fr : Writes M j (arc a X (l,r)) P := written _ _ _ _ _
    have rest : Block.HoldsList (i+2) (Induce.words a L) P := by
      apply tail.frame
      intro z _ h
      rw [Induce.length_words] at h
      exact fr.away z (.inl (by omega))
    have hx' := hx.frame hn.lt (N := P) (fun z _ h => fr.away z (.inl (by omega)))
    obtain ⟨N,u',v',x',y',out,go⟩ := ih (j := j+3) rest hx' (by omega) (by omega)
      (by omega) (hw.of_le (by omega)) (a l) (a r) (if X l || X r then 0 else 1) (X r).toNat
    refine ⟨N,u',v',x',y',fr.append out,?_⟩
    rw [List.length_cons,show j+3*(L.length+1) = j+3+3*L.length by omega,
      show 18*(L.length+1)+1 = 18+(18*L.length+1) by omega]
    exact step.trans go

variable [Fintype V]

structure Written (w q c : ℕ) (M N : Mem) (a : V → ℕ) (d : Indexed.Data V)
    (S X : Mask V) : Prop where
  words : Words w N
  graph : GraphAt N a d (8*q)
  frame : WritesIn M N c (c+12*d.vs.length+3*d.es.length)
  wires : Block.HoldsList c
    (d.wires.val.flatMap (NetLayout.record (NetNodes.key q a) (d.walkNet S X))) N
  initial : (entry M q c d).data.Bounded w
  trace : ∃ z, Run w 0 (entry M q c d) 51 z (33*d.vs.length+18*d.es.length+2) ∧
    z.mem = N ∧ z.j = c+12*d.vs.length+3*d.es.length
  halt : run w program (wireCost d) ⟨0,(entry M q c d).data⟩ =
    some (c+12*d.vs.length+3*d.es.length,wireCost d)

theorem Written.bounded (h : Written w q c M N a d S X) {s : State 13}
    (go : Runs w program ⟨0,(entry M q c d).data⟩ s t) : s.data.Bounded w :=
  go.bounded h.initial

theorem write (hn : Keys.Names a q) (hv : d.vol ≤ q) (hm : Words w M)
    (hg : GraphAt M a d (8*q)) (hs : BankAt M a S 0) (hx : BankAt M a X q)
    (lo : 14*q ≤ c) (hw : Fits w (c+12*q)) : ∃ N, Written w q c M N a d S X := by
  unfold Indexed.Data.vol at hv
  let e := 8*q+2*d.vs.length
  let f := e+2*d.es.length
  have le : f ≤ c := by unfold f e; omega
  have initial : (entry M q c d).data.Bounded w := by
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> apply hw.of_le <;> simp [entry,Bank.data] <;> omega
  obtain ⟨P,u,v,x,y,vertices,go⟩ := scanVertices (f := f) (j := c) hn d.vs
    hg.diagonal hs hx rfl (by omega) (by omega) (hw.of_le (by omega)) 0 0 0 0
  have arcs : Block.HoldsList e (Induce.words a d.es) P := by
    have h := (Block.holdsList_append_iff.mp hg).2
    rw [Induce.length_vertices] at h
    apply h.frame
    intro l _ hl
    rw [Induce.arcs,Induce.length_words] at hl
    exact vertices.away l (.inl (by omega))
  have hx' := hx.frame hn.lt (N := P) (fun z _ h => vertices.away z (.inl (by omega)))
  obtain ⟨N,u',v',x',y',edges,rest⟩ := scanArcs (e := e) (f := f) (j := c+12*d.vs.length)
    hn d.es arcs hx' rfl (by omega) (by omega) (hw.of_le (by omega)) u v x y
  let z : Bank := ⟨N,q,f,e,f,c+12*d.vs.length+3*d.es.length,u',v',x',y'⟩
  have trace : Run w 0 (entry M q c d) 51 z (33*d.vs.length+18*d.es.length+2) := by
    rw [show 33*d.vs.length+18*d.es.length+2 =
      33*d.vs.length+1+(18*d.es.length+1) by omega]
    exact go.trans rest
  have stop : step w program ⟨51,z.data⟩ = .halt (c+12*d.vs.length+3*d.es.length) :=
    step_halt (s := ⟨51,z.data⟩) (i := 8) rfl
  have total : Writes M c (d.vs.flatMap (vertex q a S X) ++ d.es.flatMap (arc a X)) N := by
    apply vertices.append
    rw [vertex_length]
    exact edges
  have frame : WritesIn M N c (c+12*d.vs.length+3*d.es.length) := by
    intro l hl
    apply total.away
    rw [List.length_append,vertex_length,arc_length,← Nat.add_assoc]
    exact hl
  refine ⟨N,(trace.bounded initial).2,?_,frame,?_,initial,⟨z,trace,rfl,rfl⟩,
    (Executes.of_runs trace (Executes.halt stop)).run_eq⟩
  · apply Block.HoldsList.frame hg
    intro l _ h
    exact frame l (.inl (by rw [Induce.length_pack] at h; omega))
  · rw [order]; exact total.held

def cost (d : Indexed.Data V) :=
  2*Publish.cost d + NetNodes.cost d + wireCost d

omit [Fintype V] in
theorem cost_eq (d : Indexed.Data V) :
    cost d = 58*d.vs.length+18*d.es.length+19 := by
  unfold cost Publish.cost NetNodes.cost wireCost
  omega

omit [Fintype V] in
theorem cost_le (d : Indexed.Data V) : cost d ≤ 58*d.vol := by
  rw [cost_eq,Indexed.Data.vol]
  omega

structure Built (q : ℕ) (M N : Mem) (a : V → ℕ) (d : Indexed.Data V) (S X : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N a d (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  nodes : Block.HoldsList (Pivot.base q) (Induce.words (NetNodes.key q a)
    (Induce.diag d.nodes.val)) N
  wires : Block.HoldsList (wireBase q)
    (d.wires.val.flatMap (NetLayout.record (NetNodes.key q a) (d.walkNet S X))) N
  trace : ∃ A B C,
    Publish.Written q M A a d S 0 ∧ Publish.Written q A B a d X q ∧
    NetNodes.Built (width q) q (Pivot.base q) B C a d ∧
    Written (width q) q (wireBase q) C N a d S X

theorem execute (hd : d.Valid) (hn : Keys.Names a q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M a d (8*q)) (S X : Mask V) :
    ∃ N, Built q M N a d S X := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have low := Pivot.low hq
  have high : Fits (width q) (wireBase q+12*q) :=
    (NetMasks.room hq).of_le (by unfold wireBase Pivot.base; omega)
  have bound : 14*q ≤ wireBase q := by unfold wireBase; omega
  have s := Publish.execute hm hd hn hv hg.diagonal (by omega : 0+q ≤ 8*q) S
  have ga : GraphAt (Slots.put M 0 q a d S) a d (8*q) :=
    Block.HoldsList.frame hg (fun i h _ => s.frame i (.inr (by omega)))
  have x := Publish.execute s.words hd hn hv ga.diagonal (by omega : q+q ≤ 8*q) X
  have gb : GraphAt (Slots.put (Slots.put M 0 q a d S) q q a d X) a d (8*q) :=
    Block.HoldsList.frame ga (fun i h _ => x.frame i (.inr (by omega)))
  obtain ⟨C,n⟩ := NetNodes.execute hd hn hv x.words gb low
    (high.of_le (by unfold wireBase; omega))
  have hs := s.result.frame hn.lt (x.frame.keep (.inl (by omega)))
  obtain ⟨N,out⟩ := write hn hv n.words n.graph
    (hs.frame hn.lt (n.frame.keep (.inl (by omega))))
    (x.result.frame hn.lt (n.frame.keep (.inl (by omega)))) bound high
  refine ⟨N,out.words,out.graph,?_,?_,out.wires,_,_,C,s,x,n,out⟩
  · have h : 42*(q*q) ≤ Pivot.base q := by unfold Pivot.base; omega
    exact (s.frame.keep (.inr (by unfold stride; omega))).trans
      ((x.frame.keep (.inr (by unfold stride; omega))).trans
        ((n.frame.keep (.inl h)).trans (out.frame.keep (.inl (by unfold wireBase; omega)))))
  · apply n.nodes.frame
    intro i _ hi
    rw [NetNodes.length] at hi
    exact out.frame i (.inl (by unfold wireBase; unfold Indexed.Data.vol at hv; omega))

theorem reach_time [DecidableEq V] (d : Indexed.Data V) (S X : Mask V) :
    (d.reach S X).time = 40*d.vs.length+7*d.es.length+32 := by
  simp only [Indexed.Data.reach,Code.time_bind,Code.time_clock,Indexed.Data.time_materialize,
    Code.time_size,Code.val_size,RamFlow.deadline,d.nodes_length,d.wires_length]
  have n : d.nodes.time = 2*d.vs.length+1 := by rw [Indexed.Data.nodes,Code.time_back]
  have m : d.wires.time = 2*d.es.length+1+(2*d.vs.length+1)+1 := by
    simp only [Indexed.Data.wires,Code.time_bind,Code.time_back,arcs_time]
  omega

theorem paid [DecidableEq V] (d : Indexed.Data V) (S X : Mask V) :
    cost d ≤ 3*(d.reach S X).time := by
  rw [cost_eq,reach_time]
  omega

end DFVS.Flat.WalkBuild
