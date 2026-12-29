import Slots

/-! # Operations on masks and outgoing vertex boundaries

An arc scan sets the destination bit if only the source belongs to
the mask. A diagonal scan implements union, intersection or difference.
The latter three operations overwrite the result without reading it.
-/
namespace DFVS.Flat.Gates
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words BankAt WritesIn)
open Indexed (Mask)

inductive Gate where
  | boundary | union | inter | diff
  deriving DecidableEq

def Gate.bin : Gate → BinOp
  | .boundary | .diff => .sub
  | .union => .or
  | .inter => .and

def Gate.bit : Gate → Bool → Bool → Bool
  | .boundary | .diff => fun x y => x && !y
  | .union => fun x y => x || y
  | .inter => fun x y => x && y

def Gate.old : Gate → Op .standard 12
  | .boundary => .load 11 10
  | _ => .copy 11 0

def program (g : Gate) : Program .standard 12 := [
  .branch (.eq 2 3) 15, .op (.load 7 2), .op (.bin .add 2 2 1),
  .op (.load 8 2), .op (.bin .add 2 2 1), .op (.bin .add 7 7 4), .op (.load 7 7),
  .op (.bin .add 9 8 5), .op (.load 9 9), .op (.bin .add 10 8 6),
  .op g.old, .op (.bin g.bin 7 7 9), .op (.bin .or 11 11 7),
  .op (.store 10 11), .jump 0, .halt 1]

theorem fixed (g : Gate) : (program g).length = 16 ∧ (program g).IsRandFree ∧
    ¬(program g).ReadsWidth := by
  cases g <;> simp [program,Gate.old,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,
    Instr.ReadsWidth,Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  u : ℕ
  v : ℕ
  r : ℕ
  p : ℕ
  z : ℕ

def Bank.data (x : Bank) : Data 12 :=
  ⟨![0,1,x.i,x.e,x.a,x.b,x.c,x.u,x.v,x.r,x.p,x.z],x.mem⟩

private def Bank.put (x : Bank) (r : Fin 12) (v : ℕ) :=
  match r.val with
  | 2 => {x with i := v}
  | 7 => {x with u := v}
  | 8 => {x with v := v}
  | 9 => {x with r := v}
  | 10 => {x with p := v}
  | 11 => {x with z := v}
  | _ => x

private theorem Bank.set (x : Bank) (r : Fin 12) (v : ℕ)
    (hr : r.val = 2 ∨ 7 ≤ r.val) : x.data.set r v = (x.put r v).data := by
  apply Data.ext
  · funext s
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) hr) | (fin_cases s <;> rfl)
  · fin_cases r <;> rfl

abbrev Run (w : ℕ) (g : Gate) (pc : ℕ) (x : Bank) (q : ℕ) (y : Bank) (steps : ℕ) :=
  Runs w (program g) ⟨pc,x.data⟩ ⟨q,y.data⟩ steps

variable {w pc q t : ℕ} {g : Gate} {x y : Bank}

private theorem load (a b : Fin 12) (v : ℕ) (hp : (program g)[pc]? = some (.op (.load a b)))
    (ha : a.val = 2 ∨ 7 ≤ a.val) (hv : x.mem (x.data.regs b) = v)
    (r : Run w g (pc+1) (x.put a v) q y t) : Run w g pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_load,Bank.set _ _ _ ha,← hv]
  rfl

private theorem alu (op : BinOp) (a b c : Fin 12) (v : ℕ)
    (hp : (program g)[pc]? = some (.op (.bin op a b c)))
    (ha : a.val = 2 ∨ 7 ≤ a.val)
    (hv : op.eval (x.data.regs b) (x.data.regs c) = v) (hw : Fits w v)
    (r : Run w g (pc+1) (x.put a v) q y t) : Run w g pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_bin,hv,Data.put_of_fits hw,Bank.set _ _ _ ha]

def prior (g : Gate) (z : Bool) := if g = .boundary then z else false

private theorem old (z : Bool) (h : g = .boundary → x.mem x.p = z.toNat)
    (r : Run w g 11 (x.put 11 (prior g z).toNat) q y t) : Run w g 10 x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨10,x.data⟩) (o := g.old) rfl ?_)
  cases g
  · rw [Gate.old,Op.eval_load,Bank.set _ _ _ (by decide)]
    change some (x.put 11 (x.mem x.p)).data = _
    rw [h rfl]; rfl
  all_goals rw [Gate.old,Op.eval_copy,Bank.set _ _ _ (by decide)] <;> first | rfl | decide

private theorem save (i v : ℕ) (hi : x.p = i) (hv : x.z = v)
    (r : Run w g 14 {x with mem := Function.update x.mem i v} q y t) :
    Run w g 13 x q y (t+1) := by
  subst i v
  exact r.head _ _ _ _ (step_op (s := ⟨13,x.data⟩) (o := .store 10 11) rfl rfl)

private theorem eval (g : Gate) (x y : Bool) :
    g.bin.eval x.toNat y.toNat = (g.bit x y).toNat := by cases g <;> cases x <;> cases y <;> rfl

private theorem merge (x y : Bool) :
    BinOp.or.eval x.toNat y.toNat = (x || y).toNat := by cases x <;> cases y <;> rfl

private theorem small (ho : Fits w 1) (x : Bool) : Fits w x.toNat := by
  cases x; exact fits_zero _; exact ho

variable {V : Type} {key : V → ℕ} {M N : Mem} {X Y Z : Mask V} {i e a b c u v : ℕ}

def next (x : Bank) (_u v : ℕ) (s r l : Bool) : Bank :=
  ⟨Function.update x.mem (v+x.c) l.toNat,x.i+2,x.e,x.a,x.b,x.c,s.toNat,v,r.toNat,v+x.c,l.toNat⟩

private theorem tick (g : Gate) (s r z : Bool) (hi : x.i+2 ≤ x.e) (he : Fits w x.e)
    (hu : x.mem x.i = u) (hv : x.mem (x.i+1) = v)
    (ha : Fits w (u+x.a)) (hb : Fits w (v+x.b)) (hc : Fits w (v+x.c))
    (hs : x.mem (u+x.a) = s.toNat) (hr : x.mem (v+x.b) = r.toNat)
    (hz : g = .boundary → x.mem (v+x.c) = z.toNat) :
    Run w g 0 x 0 (next x u v (g.bit s r) r (prior g z || g.bit s r)) 15 := by
  rcases x with ⟨M,i,e,a,b,c,j,k,l,m,n⟩
  let x : Bank := ⟨M,i,e,a,b,c,j,k,l,m,n⟩
  dsimp only at hi he hu hv ha hb hc hs hr hz
  have ho := he.of_le (show 1 ≤ e by omega)
  have h₀ : Next w (program g) ⟨0,x.data⟩ ⟨1,x.data⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 15) rfl,
      if_neg (show ¬(Cond.eq 2 3).Holds x.data from show i ≠ e by omega)]
  change Run w g 0 x 0 _ (14+1)
  refine Relation.RelatesInSteps.head _ _ _ _ h₀ ?_
  refine load 7 2 u rfl (by decide) hu ?_
  refine alu .add 2 2 1 (i+1) rfl (by decide) rfl (he.of_le (by omega)) ?_
  refine load 8 2 v rfl (by decide) hv ?_
  refine alu .add 2 2 1 (i+2) rfl (by decide) rfl (he.of_le hi) ?_
  simp [Bank.put,x]
  refine alu .add 7 7 4 (u+a) rfl (by decide) rfl ha ?_
  refine load 7 7 s.toNat rfl (by decide) hs ?_
  refine alu .add 9 8 5 (v+b) rfl (by decide) rfl hb ?_
  refine load 9 9 r.toNat rfl (by decide) hr ?_
  simp [Bank.put]
  refine alu .add 10 8 6 (v+c) rfl (by decide) rfl hc ?_
  refine old z hz ?_
  simp [Bank.put]
  refine alu g.bin 7 7 9 _ rfl (by decide) (eval g s r) (small ho _) ?_
  refine alu .or 11 11 7 _ rfl (by decide) (merge (prior g z) (g.bit s r)) (small ho _) ?_
  refine save (v+c) (prior g z || g.bit s r).toNat rfl rfl ?_
  exact .single (step_jump (t := 0) rfl)

variable [DecidableEq V]

def write (g : Gate) (X Y : Mask V) (Z : Mask V) (p : V × V) : Mask V :=
  Function.update Z p.2 (prior g (Z p.2) || g.bit (X p.1) (Y p.2))

private theorem scan (hn : Keys.Names key q) (ha : Fits w (a+q)) (hb : Fits w (b+q))
    (hc : Fits w (c+q)) (he : Fits w e) (la : a+q ≤ c) (lb : b+q ≤ c)
    (le : e ≤ c) (L : List (V × V)) (h : i+2*L.length = e)
    (hr : Block.HoldsList i (Induce.words key L) M) (hx : BankAt M key X a)
    (hy : BankAt M key Y b) (hz : BankAt M key Z c) (g : Gate) (u v r p z : ℕ) :
    ∃ y, Run w g 0 ⟨M,i,e,a,b,c,u,v,r,p,z⟩ 15 y (15*L.length+1) ∧
      WritesIn M y.mem c (c+q) ∧ BankAt y.mem key (L.foldl (write g X Y) Z) c := by
  induction L generalizing i M Z u v r p z with
  | nil =>
    have : i = e := by simpa using h
    subst i
    refine ⟨⟨M,e,e,a,b,c,u,v,r,p,z⟩,.single ?_,fun _ _ => rfl,hz⟩
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 15) rfl,if_pos (by rfl)]
  | cons pr L ih =>
    rcases pr with ⟨s,t⟩
    rw [List.length_cons,Nat.mul_succ] at h
    obtain ⟨hs,ht,tail⟩ :=
      (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have l := hn.lt s
    have j := hn.lt t
    let x : Bank := ⟨M,i,e,a,b,c,u,v,r,p,z⟩
    have one := tick (x := x) (u := key s) (v := key t) g (X s) (Y t) (Z t)
      (by unfold x; dsimp; omega) he hs ht (ha.of_le (by dsimp [x]; omega))
      (hb.of_le (by dsimp [x]; omega)) (hc.of_le (by dsimp [x]; omega)) (hx s) (hy t)
      (fun _ => hz t)
    let P := Function.update M (key t+c) (write g X Y Z (s,t) t).toNat
    have fe : WritesIn M P c (c+q) := fun _ h => Function.update_of_ne (by omega) _ _
    have hz' : BankAt P key (write g X Y Z (s,t)) c := by
      intro k
      by_cases hk : k = t
      · subst k; exact Function.update_self _ _ _
      have ne : key k+c ≠ key t+c := fun h => hk (hn.inj (Nat.add_right_cancel h))
      rw [show P (key k+c) = M (key k+c) from Function.update_of_ne ne _ _,hz k]
      simp [write,hk]
    have rest := tail.frame (mem' := P) fun z _ hi => fe z (.inl (by
      rw [Induce.length_words] at hi; omega))
    let w' := g.bit (X s) (Y t)
    obtain ⟨y,run,f,bits⟩ := ih (i := i+2) (by omega) rest
      (hx.frame hn.lt (fe.keep (.inl la))) (hy.frame hn.lt (fe.keep (.inl lb))) hz'
      w'.toNat (key t) (Y t).toNat (key t+c) (prior g (Z t) || w').toNat
    refine ⟨y,?_,fe.trans f,bits⟩
    rw [List.length_cons,show 15*(L.length+1)+1 = 15+(15*L.length+1) by omega]
    have eq : P = Function.update M (key t+c) (prior g (Z t) || w').toNat := by
      simp [P,write,w']
    rw [eq] at run
    exact one.trans run

variable {d : Indexed.Data V}

def pairs (g : Gate) (d : Indexed.Data V) :=
  if g = .boundary then d.es else Induce.diag d.vs

def cursor (g : Gate) (q : ℕ) (d : Indexed.Data V) :=
  if g = .boundary then 8*q+2*d.vs.length else 8*q

def value (g : Gate) (d : Indexed.Data V) (X Y : Mask V) : Mask V :=
  (pairs g d).foldl (write g X Y) Indexed.zero

theorem boundary (hd : d.Valid) (X : Mask V) :
    value .boundary d X X = (d.boundary X).val := by
  have eq : write .boundary X X = (fun (z : Mask V) (p : V × V) =>
      if X p.1 && !X p.2 then Function.update z p.2 true else z) := by
    funext z p v
    simp only [write,prior,Gate.bit,↓reduceIte]
    cases X p.1 <;> cases X p.2 <;> by_cases h : v = p.2 <;> simp [h]
  simp only [value,eq,pairs,↓reduceIte,Indexed.Data.boundary,Indexed.Code.val_bind,
    hd.materialize,Indexed.Code.val_scan]

theorem diagonal (hd : d.Valid) (X Y : Mask V) (hne : g ≠ .boundary) :
    value g d X Y = fun v => g.bit (X v) (Y v) := by
  funext v
  have aux (L : List V) (Z : Mask V) :
      ((Induce.diag L).foldl (write g X Y) Z) v =
      if v ∈ L then g.bit (X v) (Y v) else Z v := by
    induction L generalizing Z with
    | nil => simp [Induce.diag]
    | cons u L ih =>
      change ((Induce.diag L).foldl (write g X Y) (write g X Y Z (u,u))) v = _
      rw [ih]
      by_cases hu : v = u
      · subst u; simp [write,prior,hne]
      · simp [hu,write]
  rw [value,pairs,if_neg hne,aux,if_pos (hd.verts.all v)]

def entry (M : Mem) (q : ℕ) (d : Indexed.Data V) (g : Gate) (a b c : ℕ) : Bank :=
  let i := cursor g q d
  ⟨M,i,i+2*(pairs g d).length,a,b,c,0,0,0,0,0⟩

def cost (g : Gate) (d : Indexed.Data V) := 15*(pairs g d).length+2

structure Applied (w q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (g : Gate) (a b c : ℕ) (X Y : Mask V) : Prop where
  input : BankAt M key X a ∧ BankAt M key Y b ∧ BankAt M key Indexed.zero c
  start : (entry M q d g a b c).data.Bounded w
  trace : ∃ y, Run w g 0 (entry M q d g a b c) 15 y (15*(pairs g d).length+1) ∧
    y.mem = N ∧ step w (program g) ⟨15,y.data⟩ = .halt 1
  output : BankAt N key (value g d X Y) c
  frame : WritesIn M N c (c+q)
  words : Words w N

theorem execute (g : Gate) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words w M) (hg : Slots.GraphAt M key d (8*q))
    (hc : Fits w (c+q)) (la : a+q ≤ c) (lb : b+q ≤ c) (lc : 10*q ≤ c)
    (hx : BankAt M key X a) (hy : BankAt M key Y b) (hz : BankAt M key Indexed.zero c) :
    ∃ N, Applied w q M N key d g a b c X Y := by
  let i := cursor g q d
  let L := pairs g d
  let e := i+2*L.length
  have hr : Block.HoldsList i (Induce.words key L) M := by
    unfold i L cursor pairs
    split
    · have ha := (Block.holdsList_append_iff.mp hg).2
      rw [Induce.length_vertices] at ha
      exact ha
    · exact hg.diagonal
  have he : e ≤ c := by
    unfold Indexed.Data.vol at hv
    simp only [e,i,L,cursor,pairs,Induce.diag]
    split <;> first | omega | (rw [List.length_map]; omega)
  have hw : Fits w e := hc.of_le (by omega)
  have hf : (entry M q d g a b c).data.Bounded w := by
    have hi : Fits w i := hw.of_le (Nat.le_add_right _ _)
    have ha : Fits w a := hc.of_le (by omega)
    have hb : Fits w b := hc.of_le (by omega)
    have hl : Fits w c := hc.of_le (by omega)
    have ho : Fits w 1 := hc.of_le (by unfold Indexed.Data.vol at hv; omega)
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> first | exact fits_zero _ | exact ho | exact hi | exact hw | exact ha | exact hb | exact hl
  obtain ⟨y,go,fr,out⟩ := scan hn (hc.of_le (by omega)) (hc.of_le (by omega)) hc
    hw la lb he L rfl hr hx hy hz g 0 0 0 0 0
  exact ⟨_,⟨hx,hy,hz⟩,hf,⟨y,go,rfl,step_halt (s := ⟨15,y.data⟩) (i := 1) rfl⟩,
    out,fr,(go.bounded hf).2⟩

theorem Applied.halt (h : Applied w q M N key d g a b c X Y) :
    run w (program g) (cost g d) ⟨0,(entry M q d g a b c).data⟩ = some (1,cost g d) := by
  obtain ⟨y,go,_,stop⟩ := h.trace
  exact (Executes.of_runs go (Executes.halt stop)).run_eq

end DFVS.Flat.Gates
