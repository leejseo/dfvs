import Slots

/-!
# Four split-network wires for each live vertex

The input consists of the original diagonal records and six sparse mask
banks. Output is a sequence of source, target, capacity triples, including
the inactive wires. Every branch that chooses a word to store takes the
same number of instructions on either outcome.
-/
namespace DFVS.Flat.NetVertex
open Cslib.WordRAM
open Induce (Mem Writes)
open Slots (BankAt GraphAt Words WritesIn)
open Indexed (Mask)

variable {V : Type} {d : Indexed.Data V} {a : V → ℕ}
  {W S T U I D : Mask V} {q w p i e j c u x y z t pc dst : ℕ} {M N : Mem}

def records (q : ℕ) (a : V → ℕ) (W S T U : Mask V) (p : ℕ) (I D : Mask V) (v : V) :
    List ℕ :=
  [2*q, if S v || I v then a v else 2*q, p+1,
   if U v then q+a v else 2*q+1, 2*q+1, p+1,
   q+a v, a v, if W v then p+1 else 1,
   if D v || T v then a v else 2*q+1, 2*q+1, if D v then p+1 else 1]

@[simp] theorem length_records (q : ℕ) (a : V → ℕ) (W S T U : Mask V) (p : ℕ) (I D : Mask V)
    (L : List V) : (L.flatMap (records q a W S T U p I D)).length = 12*L.length := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
    exact Nat.add_comm _ _

/-- Constants and bases occupy registers 0 through 9. The input cursor,
limit and output cursor are registers 10, 11, 12. The four temporary
words hold the original and gate keys followed by two mask bits or addresses. -/
def program : Program .standard 17 := [
  -- 0. Consume a diagonal, then read S and I.
  .branch (.eq 10 11) 61, .op (.load 13 10), .op (.bin .add 10 10 2),
  .op (.bin .add 14 3 13), .op (.load 15 14), .op (.bin .add 16 13 7),
  .op (.load 16 16), .op (.bin .or 15 15 16),
  -- 8. Source wire.
  .op (.store 12 4), .op (.bin .add 12 12 1),
  .branch (.eq 15 0) 13, .op (.store 12 13), .jump 15, .op (.store 12 4), .jump 15,
  .op (.bin .add 12 12 1), .op (.store 12 9), .op (.bin .add 12 12 1),
  -- 18. Gate-to-sink wire from U.
  .op (.bin .add 15 13 6), .op (.load 15 15),
  .branch (.eq 15 0) 23, .op (.store 12 14), .jump 25, .op (.store 12 5), .jump 25,
  .op (.bin .add 12 12 1), .op (.store 12 5), .op (.bin .add 12 12 1),
  .op (.store 12 9), .op (.bin .add 12 12 1),
  -- 30. Gate-to-original wire with capacity determined by W.
  .op (.store 12 14), .op (.bin .add 12 12 1), .op (.store 12 13), .op (.bin .add 12 12 1),
  .op (.load 15 13),
  .branch (.eq 15 0) 38, .op (.store 12 9), .jump 40, .op (.store 12 1), .jump 40,
  .op (.bin .add 12 12 1),
  -- 41. Original-to-sink wire from D and T.
  .op (.bin .add 15 13 4), .op (.load 15 15), .op (.bin .add 16 13 8),
  .op (.load 16 16), .op (.bin .or 15 16 15),
  .branch (.eq 15 0) 49, .op (.store 12 13), .jump 51, .op (.store 12 5), .jump 51,
  .op (.bin .add 12 12 1), .op (.store 12 5), .op (.bin .add 12 12 1),
  .branch (.eq 16 0) 57, .op (.store 12 9), .jump 59, .op (.store 12 1), .jump 59,
  .op (.bin .add 12 12 1), .jump 0, .halt 12]

theorem fixed : program.length = 62 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  q : ℕ
  p : ℕ
  i : ℕ
  e : ℕ
  j : ℕ
  u : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

def Bank.data (b : Bank) : Data 17 :=
  ⟨![0,1,2,b.q,2*b.q,2*b.q+1,3*b.q,4*b.q,5*b.q,b.p+1,b.i,b.e,b.j,b.u,b.x,b.y,b.z],b.mem⟩

def entry (M : Mem) (q c p : ℕ) (d : Indexed.Data V) : State 17 :=
  ⟨0,Bank.data ⟨M,q,p,8*q,8*q+2*d.vs.length,c,0,0,0,0⟩⟩

def cost (d : Indexed.Data V) := 51*d.vs.length+2

theorem cost_le (d : Indexed.Data V) : cost d ≤ 60*d.vol := by
  unfold cost Indexed.Data.vol
  omega

private def Bank.put (b : Bank) (r : Fin 17) (v : ℕ) : Bank :=
  match r.val with
  | 10 => {b with i := v}
  | 12 => {b with j := v}
  | 13 => {b with u := v}
  | 14 => {b with x := v}
  | 15 => {b with y := v}
  | 16 => {b with z := v}
  | _ => b

private theorem Bank.set (b : Bank) (r : Fin 17) (v : ℕ) (hr : r.val = 10 ∨ 12 ≤ r.val) :
    b.data.set r v = (b.put r v).data := by
  apply Data.ext
  · funext s
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) hr) | (fin_cases s <;> rfl)
  · fin_cases r <;> rfl

abbrev Run (w pc : ℕ) (b : Bank) (dst : ℕ) (f : Bank) (t : ℕ) :=
  Runs w program ⟨pc,b.data⟩ ⟨dst,f.data⟩ t

variable {b f : Bank}

private theorem load (r s : Fin 17) (v : ℕ) (hp : program[pc]? = some (.op (.load r s)))
    (hr : r.val = 10 ∨ 12 ≤ r.val) (hv : b.mem (b.data.regs s) = v)
    (go : Run w (pc+1) (b.put r v) dst f t) : Run w pc b dst f (t+1) := by
  refine go.head _ _ _ _ (step_op (s := ⟨pc,b.data⟩) hp ?_)
  rw [Op.eval_load,Bank.set _ _ _ hr,← hv]; rfl

private theorem alu (op : BinOp) (r s h : Fin 17) (v : ℕ)
    (hp : program[pc]? = some (.op (.bin op r s h))) (hr : r.val = 10 ∨ 12 ≤ r.val)
    (hv : op.eval (b.data.regs s) (b.data.regs h) = v) (hw : Fits w v)
    (go : Run w (pc+1) (b.put r v) dst f t) : Run w pc b dst f (t+1) := by
  refine go.head _ _ _ _ (step_op (s := ⟨pc,b.data⟩) hp ?_)
  rw [Op.eval_bin,hv,Data.put_of_fits hw,Bank.set _ _ _ hr]

private def Bank.store (b : Bank) (v : ℕ) := {b with mem := Function.update b.mem b.j v}

private def Bank.emit (b : Bank) (v : ℕ) := {b.store v with j := b.j+1}

private theorem save (r : Fin 17) (v : ℕ) (hp : program[pc]? = some (.op (.store 12 r)))
    (hv : b.data.regs r = v) : Next w program ⟨pc,b.data⟩ ⟨pc+1,(b.store v).data⟩ := by
  subst v
  exact step_op (s := ⟨pc,b.data⟩) hp rfl

private theorem inc (hp : program[pc]? = some (.op (.bin .add 12 12 1)))
    (hw : Fits w (b.j+1)) (go : Run w (pc+1) {b with j := b.j+1} dst f t) :
    Run w pc b dst f (t+1) :=
  alu .add 12 12 1 _ hp (by decide) rfl hw go

private theorem emit (r : Fin 17) (v : ℕ) (hs : program[pc]? = some (.op (.store 12 r)))
    (hi : program[pc+1]? = some (.op (.bin .add 12 12 1))) (hv : b.data.regs r = v)
    (hw : Fits w (b.j+1)) (go : Run w (pc+2) (b.emit v) dst f t) : Run w pc b dst f (t+2) :=
  (inc (b := b.store v) hi hw go).head _ _ _ _ (save r v hs hv)

private theorem choose (r yes no : Fin 17) (a : Bool) (m n : ℕ)
    (h₀ : program[pc]? = some (.branch (.eq r 0) (pc+3)))
    (h₁ : program[pc+1]? = some (.op (.store 12 yes)))
    (h₂ : program[pc+2]? = some (.jump (pc+5)))
    (h₃ : program[pc+3]? = some (.op (.store 12 no)))
    (h₄ : program[pc+4]? = some (.jump (pc+5)))
    (h₅ : program[pc+5]? = some (.op (.bin .add 12 12 1)))
    (ha : b.data.regs r = a.toNat) (hm : b.data.regs yes = m) (hn : b.data.regs no = n)
    (hw : Fits w (b.j+1)) (go : Run w (pc+6) (b.emit (if a then m else n)) dst f t) :
    Run w pc b dst f (t+4) := by
  have cond : (Cond.eq r 0).Holds b.data ↔ a.toNat = 0 := by
    change b.data.regs r = 0 ↔ _
    rw [ha]
  cases a with
  | false =>
    have test : Next w program ⟨pc,b.data⟩ ⟨pc+3,b.data⟩ := by
      unfold Next
      rw [step_branch (s := ⟨pc,b.data⟩) h₀,if_pos (cond.mpr rfl)]
    have jump := step_jump (w := w) (s := ⟨pc+4,(b.store n).data⟩) h₄
    exact .head _ _ _ _ test (.head _ _ _ _ (save no n h₃ hn)
      (.head _ _ _ _ jump (inc (b := b.store n) h₅ hw go)))
  | true =>
    have test : Next w program ⟨pc,b.data⟩ ⟨pc+1,b.data⟩ := by
      unfold Next
      rw [step_branch (s := ⟨pc,b.data⟩) h₀,if_neg (cond.not.mpr Nat.one_ne_zero)]
    have jump := step_jump (w := w) (s := ⟨pc+2,(b.store m).data⟩) h₂
    exact .head _ _ _ _ test (.head _ _ _ _ (save yes m h₁ hm)
      (.head _ _ _ _ jump (inc (b := b.store m) h₅ hw go)))

private def triple (M : Mem) (j u x y : ℕ) :=
  Function.update (Function.update (Function.update M j u) (j+1) x) (j+2) y

private theorem written (M : Mem) (j u x y : ℕ) :
    Writes M j [u,x,y] (triple M j u x y) := by
  constructor
  · rw [Block.holdsList_cons_iff,Block.holdsList_cons_iff,Block.holdsList_cons_iff]
    simp [triple,Block.holdsList_nil]
  intro l hl
  change l < j ∨ j+3 ≤ l at hl
  rw [triple,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

private theorem union (a b : Bool) :
    BinOp.or.eval a.toNat b.toNat = (a || b).toNat := by cases a <;> cases b <;> rfl

private theorem bit_le (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide

private theorem first (s r : Bool) (ht : i+2 ≤ e) (he : e ≤ j) (hu : M i = u)
    (hk : u < q) (lo : 14*q ≤ j) (hw : Fits w (j+3))
    (hs : M (u+q) = s.toNat) (hr : M (u+4*q) = r.toNat) :
    Run w 0 ⟨M,q,p,i,e,j,c,x,y,z⟩ 18
      ⟨triple M j (2*q) (if s || r then u else 2*q) (p+1),
       q,p,i+2,e,j+3,u,q+u,(s || r).toNat,r.toNat⟩ 16 := by
  have eq : M (q+u) = s.toNat := by rw [Nat.add_comm]; exact hs
  refine Relation.RelatesInSteps.head _ ⟨1,(Bank.data ⟨M,q,p,i,e,j,c,x,y,z⟩)⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 10 11) (t := 61) rfl,if_neg (by change i ≠ e; omega)]
  refine load 13 10 u rfl (by decide) hu ?_
  refine alu .add 10 10 2 (i+2) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine alu .add 14 3 13 (q+u) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 15 14 s.toNat rfl (by decide) eq ?_
  refine alu .add 16 13 7 (u+4*q) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 16 16 r.toNat rfl (by decide) hr ?_
  refine alu .or 15 15 16 _ rfl (by decide) (union s r)
    (hw.of_le ((bit_le _).trans (by omega))) ?_
  refine emit 4 (2*q) rfl rfl rfl (hw.of_le (show j+1 ≤ _ by omega)) ?_
  refine choose 15 13 4 (s || r) u (2*q) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hw.of_le (show j+2 ≤ _ by omega)) ?_
  exact emit 9 (p+1) rfl rfl rfl hw (.refl _)

private theorem second (s : Bool) (hk : u < q) (lo : 14*q ≤ j) (hw : Fits w (j+3))
    (hs : M (u+3*q) = s.toNat) :
    Run w 18 ⟨M,q,p,i,e,j,u,q+u,y,z⟩ 30
      ⟨triple M j (if s then q+u else 2*q+1) (2*q+1) (p+1),
       q,p,i,e,j+3,u,q+u,s.toNat,z⟩ 10 := by
  refine alu .add 15 13 6 (u+3*q) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 15 15 s.toNat rfl (by decide) hs ?_
  refine choose 15 14 5 s (q+u) (2*q+1) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hw.of_le (show j+1 ≤ _ by omega)) ?_
  refine emit 5 (2*q+1) rfl rfl rfl (hw.of_le (show j+2 ≤ _ by omega)) ?_
  exact emit 9 (p+1) rfl rfl rfl hw (.refl _)

private theorem third (s : Bool) (hk : u < q) (lo : 14*q ≤ j) (hw : Fits w (j+3))
    (hs : M u = s.toNat) :
    Run w 30 ⟨M,q,p,i,e,j,u,q+u,y,z⟩ 41
      ⟨triple M j (q+u) u (if s then p+1 else 1),q,p,i,e,j+3,u,q+u,s.toNat,z⟩ 9 := by
  refine emit 14 (q+u) rfl rfl rfl (hw.of_le (show j+1 ≤ _ by omega)) ?_
  refine emit 13 u rfl rfl rfl (hw.of_le (show j+2 ≤ _ by omega)) ?_
  have hs' : Function.update (Function.update M j (q+u)) (j+1) u u = s.toNat := by
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),hs]
  refine load 15 13 s.toNat rfl (by decide) hs' ?_
  exact choose 15 9 1 s (p+1) 1 rfl rfl rfl rfl rfl rfl rfl rfl rfl hw (.refl _)

private theorem fourth (d t : Bool) (hk : u < q) (lo : 14*q ≤ j) (hw : Fits w (j+3))
    (hd : M (u+5*q) = d.toNat) (ht : M (u+2*q) = t.toNat) :
    Run w 41 ⟨M,q,p,i,e,j,u,q+u,y,z⟩ 0
      ⟨triple M j (if d || t then u else 2*q+1) (2*q+1) (if d then p+1 else 1),
       q,p,i,e,j+3,u,q+u,(d || t).toNat,d.toNat⟩ 16 := by
  refine alu .add 15 13 4 (u+2*q) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 15 15 t.toNat rfl (by decide) ht ?_
  refine alu .add 16 13 8 (u+5*q) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 16 16 d.toNat rfl (by decide) hd ?_
  refine alu .or 15 16 15 _ rfl (by decide) (union d t)
    (hw.of_le ((bit_le _).trans (by omega))) ?_
  refine choose 15 13 5 (d || t) u (2*q+1) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (hw.of_le (show j+1 ≤ _ by omega)) ?_
  refine emit 5 (2*q+1) rfl rfl rfl (hw.of_le (show j+2 ≤ _ by omega)) ?_
  refine choose 16 9 1 d (p+1) 1 rfl rfl rfl rfl rfl rfl rfl rfl rfl hw ?_
  exact .single (step_jump (t := 0) rfl)

/-- A convenient way to transport all six input banks across one
or more stores to the output interval. -/
private structure Inputs (M : Mem) (q : ℕ) (a : V → ℕ) (W S T U I D : Mask V) : Prop where
  w : BankAt M a W 0
  s : BankAt M a S q
  t : BankAt M a T (2*q)
  u : BankAt M a U (3*q)
  i : BankAt M a I (4*q)
  d : BankAt M a D (5*q)

private theorem Inputs.carry (r : Inputs M q a W S T U I D) (hn : Keys.Names a q)
    {l : List ℕ} (fr : Writes M j l N) (lo : 14*q ≤ j) : Inputs N q a W S T U I D := by
  have keep {s : ℕ} (b : s+q ≤ j) : Slots.Keep M N s (s+q) :=
    fun i _ hi => fr.away i (.inl (hi.trans_le b))
  exact ⟨r.w.frame hn.lt (keep (by omega)),r.s.frame hn.lt (keep (by omega)),
    r.t.frame hn.lt (keep (by omega)),r.u.frame hn.lt (keep (by omega)),
    r.i.frame hn.lt (keep (by omega)),r.d.frame hn.lt (keep (by omega))⟩

private theorem iteration (v : V) (hn : Keys.Names a q) (hi : i+2 ≤ e) (he : e ≤ j)
    (heads : M i = a v) (m : Inputs M q a W S T U I D)
    (lo : 14*q ≤ j) (hf : Fits w (j+12)) (p u x y z : ℕ) :
    ∃ N, Writes M j (records q a W S T U p I D v) N ∧
      Run w 0 ⟨M,q,p,i,e,j,u,x,y,z⟩ 0
        ⟨N,q,p,i+2,e,j+12,a v,q+a v,(D v || T v).toNat,(D v).toNat⟩ 51 := by
  have hk := hn.lt v
  have g₁ := first (p := p) (c := u) (x := x) (y := y) (z := z)
    (S v) (I v) hi he heads hk lo (hf.of_le (by omega)) (m.s v) (m.i v)
  have f₁ := written M j (2*q) (if S v || I v then a v else 2*q) (p+1)
  have m₁ := m.carry hn f₁ lo
  have g₂ := second (p := p) (i := i+2) (e := e) (j := j+3)
    (y := (S v || I v).toNat) (z := (I v).toNat)
    (U v) hk (by omega) (hf.of_le (by omega)) (m₁.u v)
  have f₂ := f₁.append (written _ _ (if U v then q+a v else 2*q+1) (2*q+1) (p+1))
  have m₂ := m.carry hn f₂ lo
  have g₃ := third (p := p) (i := i+2) (e := e) (j := j+6)
    (y := (U v).toNat) (z := (I v).toNat)
    (W v) hk (by omega) (hf.of_le (by omega)) (m₂.w v)
  have f₃ := f₂.append (written _ _ (q+a v) (a v) (if W v then p+1 else 1))
  have m₃ := m.carry hn f₃ lo
  have g₄ := fourth (p := p) (i := i+2) (e := e) (j := j+9)
    (y := (W v).toNat) (z := (I v).toNat)
    (D v) (T v) hk (by omega) hf (m₃.d v) (m₃.t v)
  have f₄ := f₃.append (written _ _ (if D v || T v then a v else 2*q+1) (2*q+1)
    (if D v then p+1 else 1))
  exact ⟨_,f₄,((g₁.trans g₂).trans g₃).trans g₄⟩

private theorem scan (hn : Keys.Names a q) (L : List V)
    (hr : Block.HoldsList i (Induce.words a (Induce.diag L)) M)
    (m : Inputs M q a W S T U I D) (hi : i+2*L.length = e) (he : e ≤ j)
    (lo : 14*q ≤ j) (hf : Fits w (j+12*L.length)) (p u x y z : ℕ) :
    ∃ N u' x' y' z', Writes M j (L.flatMap (records q a W S T U p I D)) N ∧
      Run w 0 ⟨M,q,p,i,e,j,u,x,y,z⟩ 61
        ⟨N,q,p,e,e,j+12*L.length,u',x',y',z'⟩ (51*L.length+1) := by
  induction L generalizing i j M u x y z with
  | nil =>
    have : i = e := by simpa using hi
    subst i
    refine ⟨M,u,x,y,z,⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩,.single ?_⟩
    unfold Next
    rw [step_branch (c := .eq 10 11) (t := 61) rfl,if_pos (by rfl)]
    rfl
  | cons v L ih =>
    obtain ⟨hv,_,tail⟩ :=
      (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    rw [List.length_cons,Nat.mul_succ] at hi hf
    obtain ⟨P,fr,run⟩ := iteration v hn (by omega) he hv m lo (hf.of_le (by omega)) p u x y z
    have unread : Block.HoldsList (i+2) (Induce.words a (Induce.diag L)) P := by
      apply tail.frame
      intro l _ h
      rw [Induce.length_words,List.length_map] at h
      exact fr.away l (.inl (by omega))
    obtain ⟨N,u',x',y',z',out,go⟩ := ih (j := j+12) unread (m.carry hn fr lo)
      (by omega) (by omega) (by omega) (hf.of_le (by omega)) (a v) (q+a v)
      (D v || T v).toNat (D v).toNat
    refine ⟨N,u',x',y',z',fr.append out,?_⟩
    rw [List.length_cons,show j+12*(L.length+1) = j+12+12*L.length by omega,
      show 51*(L.length+1)+1 = 51+(51*L.length+1) by omega]
    exact run.trans go

structure Written (w q c : ℕ) (M N : Mem) (a : V → ℕ) (d : Indexed.Data V)
    (W S T U : Mask V) (p : ℕ) (I D : Mask V) : Prop where
  valid : d.Valid
  words : Words w N
  frame : WritesIn M N c (c+12*d.vs.length)
  graph : GraphAt N a d (8*q)
  output : Block.HoldsList c (d.vs.flatMap (records q a W S T U p I D)) N
  written : Writes M c (d.vs.flatMap (records q a W S T U p I D)) N
  initial : (entry M q c p d).data.Bounded w
  trace :
    let e := 8*q+2*d.vs.length
    ∃ u x y z, Runs w program (entry M q c p d)
      ⟨61,Bank.data ⟨N,q,p,e,e,c+12*d.vs.length,u,x,y,z⟩⟩ (51*d.vs.length+1)
  halt : run w program (cost d) (entry M q c p d) = some (c+12*d.vs.length,cost d)
  le : cost d ≤ 60*d.vol

theorem Written.bounded (h : Written w q c M N a d W S T U p I D) {s : State 17}
    (go : Runs w program (entry M q c p d) s t) : s.data.Bounded w :=
  go.bounded h.initial

theorem executeWide (hd : d.Valid) (hn : Keys.Names a q) (hv : d.vol ≤ q) (hm : Words w M)
    (hg : GraphAt M a d (8*q)) (hw : BankAt M a W 0) (hs : BankAt M a S q)
    (ht : BankAt M a T (2*q)) (hu : BankAt M a U (3*q)) (hp : p ≤ 2*q)
    (hi : BankAt M a I (4*q)) (hd' : BankAt M a D (5*q)) (lo : 14*q ≤ c)
    (hf : Fits w (c+12*q)) :
    ∃ N, Written w q c M N a d W S T U p I D := by
  unfold Indexed.Data.vol at hv
  let e := 8*q+2*d.vs.length
  have initial : (entry M q c p d).data.Bounded w := by
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> apply hf.of_le <;> simp [entry,Bank.data] <;> omega
  obtain ⟨N,u,x,y,z,out,go⟩ := scan hn d.vs hg.diagonal ⟨hw,hs,ht,hu,hi,hd'⟩ rfl
    (by omega : 8*q+2*d.vs.length ≤ c) lo (hf.of_le (by omega)) p 0 0 0 0
  have frame : WritesIn M N c (c+12*d.vs.length) := by
    intro l h
    apply out.away
    rw [length_records]
    exact h
  let f : Bank := ⟨N,q,p,e,e,c+12*d.vs.length,u,x,y,z⟩
  have stop : step w program ⟨61,f.data⟩ = .halt (c+12*d.vs.length) :=
    step_halt (s := ⟨61,f.data⟩) (i := 12) rfl
  refine ⟨N,hd,(go.bounded initial).2,frame,?_,out.held,out,initial,⟨u,x,y,z,go⟩,
    (Executes.of_runs go (Executes.halt stop)).run_eq,cost_le d⟩
  refine Block.HoldsList.frame hg (fun l _ h => frame l (.inl ?_))
  rw [Induce.length_pack] at h
  omega

theorem execute (hd : d.Valid) (hn : Keys.Names a q) (hv : d.vol ≤ q) (hm : Words w M)
    (hg : GraphAt M a d (8*q)) (hw : BankAt M a W 0) (hs : BankAt M a S q)
    (ht : BankAt M a T (2*q)) (hu : BankAt M a U (3*q)) (hp : p ≤ q)
    (hi : BankAt M a I (4*q)) (hd' : BankAt M a D (5*q)) (lo : 14*q ≤ c)
    (hf : Fits w (c+12*q)) :
    ∃ N, Written w q c M N a d W S T U p I D :=
  executeWide hd hn hv hm hg hw hs ht hu (by omega) hi hd' lo hf

end DFVS.Flat.NetVertex
