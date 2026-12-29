import Slots

/-!
# Testing one intersection guess and materializing the residual mask

The scan visits each diagonal once. On bits, truncated subtraction
computes set difference. Three counters give the size of the guess,
the size of the remainder, and the number of violations of inclusion.
Only the third outcome requires the indexed isolation and solver call.
-/
namespace DFVS.Flat.GuessGuard
open Cslib.WordRAM
open Induce (Mem vertices)
open Indexed (Mask Code diff)
open Slots (width Words BankAt)

/-- Registers 0,1,2 are constants. Registers 3 and 4 are the cursor and
limit, 5 and 6 the W and output bases, 7 the budget, and 8 through 10
the counters for I, W minus I, and I minus W. The four remaining words
hold the current key, two bits and a temporary. -/
def program : Program .standard 15 := [
  .branch (.eq 3 4) 14, .op (.load 11 3), .op (.bin .add 3 3 2),
  .op (.load 12 11), .op (.bin .add 13 11 5), .op (.load 13 13),
  .op (.bin .add 8 8 12), .op (.bin .sub 14 12 13), .op (.bin .add 10 10 14),
  .op (.bin .sub 13 13 12), .op (.bin .add 9 9 13),
  .op (.bin .add 14 11 6), .op (.store 14 13), .jump 0,
  -- 14. Reject an invalid guess, accept a full guess, or continue.
  .branch (.lt 0 10) 19, .branch (.lt 7 8) 19, .branch (.eq 9 0) 18,
  .halt 2, .halt 1, .halt 0]

theorem fixed : program.length = 20 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  g : ℕ
  out : ℕ
  j : ℕ
  count : ℕ
  rest : ℕ
  bad : ℕ
  key : ℕ
  a : ℕ
  b : ℕ
  tmp : ℕ

def Bank.data (z : Bank) : Data 15 :=
  ⟨![0,1,2,z.i,z.e,z.g,z.out,z.j,z.count,z.rest,z.bad,z.key,z.a,z.b,z.tmp],z.mem⟩

private def Bank.put (z : Bank) (r : Fin 15) (v : ℕ) :=
  match r.val with
  | 3 => {z with i := v}
  | 8 => {z with count := v}
  | 9 => {z with rest := v}
  | 10 => {z with bad := v}
  | 11 => {z with key := v}
  | 12 => {z with a := v}
  | 13 => {z with b := v}
  | 14 => {z with tmp := v}
  | _ => z

private theorem Bank.set (z : Bank) (r : Fin 15) (v : ℕ)
    (hr : r.val = 3 ∨ 8 ≤ r.val) :
    z.data.set r v = (z.put r v).data := by
  apply Data.ext
  · funext s
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) hr) | (fin_cases s <;> rfl)
  · fin_cases r <;> rfl

abbrev Run (w pc : ℕ) (x : Bank) (q : ℕ) (y : Bank) (steps : ℕ) :=
  Runs w program ⟨pc,x.data⟩ ⟨q,y.data⟩ steps

variable {w pc q t : ℕ} {x y : Bank}

private theorem test (c : Cond 15) (j : ℕ) (hp : program[pc]? = some (.branch c j))
    (hc : c.Holds x.data) (r : Run w j x q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) hp,if_pos hc]

private theorem skip (c : Cond 15) (j : ℕ) (hp : program[pc]? = some (.branch c j))
    (hc : ¬c.Holds x.data) (r : Run w (pc+1) x q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) hp,if_neg hc]

private theorem load (a b : Fin 15) (v : ℕ) (hp : program[pc]? = some (.op (.load a b)))
    (ha : a.val = 3 ∨ 8 ≤ a.val) (hv : x.mem (x.data.regs b) = v)
    (r : Run w (pc+1) (x.put a v) q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_load,Bank.set _ _ _ ha,← hv]
  rfl

private theorem alu (op : BinOp) (a b c : Fin 15) (v : ℕ)
    (hp : program[pc]? = some (.op (.bin op a b c)))
    (ha : a.val = 3 ∨ 8 ≤ a.val)
    (hv : op.eval (x.data.regs b) (x.data.regs c) = v) (hw : Fits w v)
    (r : Run w (pc+1) (x.put a v) q y t) : Run w pc x q y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp ?_)
  rw [Op.eval_bin,hv,Data.put_of_fits hw,Bank.set _ _ _ ha]

private theorem save (i v : ℕ) (hp : program[pc]? = some (.op (.store 14 13)))
    (hi : x.tmp = i) (hv : x.b = v)
    (r : Run w (pc+1) {x with mem := Function.update x.mem i v} q y t) :
    Run w pc x q y (t+1) := by
  subst i v
  exact r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) hp rfl)

private theorem subtract (x y : Bool) :
    BinOp.sub.eval x.toNat y.toNat = (x && !y).toNat := by
  cases x <;> cases y <;> rfl

private theorem bit_le (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide

variable {M N : Mem} {i e g j n m c u a b h z : ℕ}

private theorem record (s r : Bool) (hi : i+2 ≤ e) (he : Fits w e)
    (hu : M i = u) (hs : M u = s.toNat) (hr : M (u+g) = r.toNat)
    (hg : u+g < i) (ho : u+h < i)
    (hn : Fits w (n+1)) (hm : Fits w (m+1)) (hc : Fits w (c+1)) :
    Run w 0 ⟨M,i,e,g,h,j,n,m,c,q,a,b,z⟩ 0
      ⟨Function.update M (u+h) (r && !s).toNat,i+2,e,g,h,j,
        n+s.toNat,m+(r && !s).toNat,c+(s && !r).toNat,u,s.toNat,(r && !s).toNat,u+h⟩ 14 := by
  have one : Fits w 1 := he.of_le (by omega)
  refine skip (.eq 3 4) 14 rfl (show i ≠ e by omega) ?_
  refine load 11 3 u rfl (by decide) hu ?_
  refine alu .add 3 3 2 (i+2) rfl (by decide) rfl (he.of_le hi) ?_
  refine load 12 11 s.toNat rfl (by decide) hs ?_
  refine alu .add 13 11 5 (u+g) rfl (by decide) rfl (he.of_le (by omega)) ?_
  refine load 13 13 r.toNat rfl (by decide) hr ?_
  refine alu .add 8 8 12 (n+s.toNat) rfl (by decide) rfl
    (hn.of_le (Nat.add_le_add_left (bit_le s) _)) ?_
  refine alu .sub 14 12 13 _ rfl (by decide) (subtract s r) (one.of_le (bit_le _)) ?_
  refine alu .add 10 10 14 (c+(s && !r).toNat) rfl (by decide) rfl
    (hc.of_le (Nat.add_le_add_left (bit_le _) _)) ?_
  refine alu .sub 13 13 12 _ rfl (by decide) (subtract r s) (one.of_le (bit_le _)) ?_
  refine alu .add 9 9 13 (m+(r && !s).toNat) rfl (by decide) rfl
    (hm.of_le (Nat.add_le_add_left (bit_le _) _)) ?_
  refine alu .add 14 11 6 (u+h) rfl (by decide) rfl (he.of_le (by omega)) ?_
  refine save (u+h) (r && !s).toNat rfl rfl rfl ?_
  exact .single (step_jump (t := 0) rfl)

/-- The three halts distinguish failure, immediate success and an
indexed call on the isolated graph. -/
def flag (j n m c : ℕ) := if c = 0 ∧ n ≤ j then (if m = 0 then 1 else 2) else 0

private theorem finish (x : Bank) (w : ℕ) :
    ∃ t ≤ 4, Executes w program ⟨14,x.data⟩ (flag x.j x.count x.rest x.bad) t := by
  have reject : step w program ⟨19,x.data⟩ = .halt 0 :=
    step_halt (i := 0) (s := ⟨19,x.data⟩) rfl
  by_cases hc : 0 < x.bad
  · have go : Run w 14 x 19 x 1 := test (.lt 0 10) 19 rfl hc (.refl _)
    rw [flag,if_neg (by omega)]
    exact ⟨2,by decide,Executes.of_runs go (Executes.halt reject)⟩
  by_cases hj : x.j < x.count
  · have go : Run w 14 x 19 x 2 :=
      skip (.lt 0 10) 19 rfl hc (test (.lt 7 8) 19 rfl hj (.refl _))
    rw [flag,if_neg (by omega)]
    exact ⟨3,by decide,Executes.of_runs go (Executes.halt reject)⟩
  rw [flag,if_pos (by omega)]
  by_cases hm : x.rest = 0
  · have go : Run w 14 x 18 x 3 := skip (.lt 0 10) 19 rfl hc
      (skip (.lt 7 8) 19 rfl hj (test (.eq 9 0) 18 rfl hm (.refl _)))
    rw [if_pos hm]
    exact ⟨4,le_rfl,Executes.of_runs go (Executes.halt (step_halt (i := 1) rfl))⟩
  have go : Run w 14 x 17 x 3 := skip (.lt 0 10) 19 rfl hc
    (skip (.lt 7 8) 19 rfl hj (skip (.eq 9 0) 18 rfl hm (.refl _)))
  rw [if_neg hm]
  exact ⟨4,le_rfl,Executes.of_runs go (Executes.halt (step_halt (i := 2) rfl))⟩

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {I W : Mask V} {p : ℕ}

private theorem count_cons (S : Mask V) (v : V) (L : List V) :
    ((v::L).filter S).length = (S v).toNat + (L.filter S).length := by
  cases h : S v <;> simp [h,Nat.add_comm]

private theorem scan (L : List V) (hn : Keys.Names key q)
    (_hg : q ≤ g) (hgap : g+q ≤ 3*q) (hi : 8*q ≤ i)
    (he : i+2*L.length = e) (hw : Fits w e)
    (ha : Fits w (n+L.length)) (hb : Fits w (m+L.length)) (hc : Fits w (c+L.length))
    (hr : Block.HoldsList i (Induce.words key (Induce.diag L)) M)
    (hI : BankAt M key I 0) (hW : BankAt M key W g) :
    ∃ N p' a' b' z',
      (∀ x ∈ L, N (key x+5*q) = (diff W I x).toNat) ∧
      (∀ y, (∀ x ∈ L, y ≠ key x+5*q) → N y = M y) ∧
      Run w 0 ⟨M,i,e,g,5*q,j,n,m,c,p,a,b,z⟩ 14
        ⟨N,e,e,g,5*q,j,n+(L.filter I).length,m+(L.filter (diff W I)).length,
          c+(L.filter (diff I W)).length,p',a',b',z'⟩ (14*L.length+1) := by
  induction L generalizing M i n m c p a b z with
  | nil =>
    have : i = e := by simpa using he
    subst i
    exact ⟨M,p,a,b,z,by simp,by simp,test (.eq 3 4) 14 rfl rfl (.refl _)⟩
  | cons x L ih =>
    rw [List.length_cons] at he ha hb hc
    have hx := hn.lt x
    obtain ⟨hu,_,ht⟩ := (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have go := record (j := j) (q := p) (a := a) (b := b) (z := z) (h := 5*q)
      (n := n) (m := m) (c := c) (g := g) (I x) (W x) (by omega) hw hu (hI x) (hW x)
      (by omega) (by omega) (ha.of_le (by omega)) (hb.of_le (by omega)) (hc.of_le (by omega))
    let D := diff W I
    let P := Function.update M (key x+5*q) (D x).toNat
    have gI : BankAt P key I 0 := by
      intro u
      have := hn.lt u
      exact (Function.update_of_ne (by omega : key u+0 ≠ key x+5*q) _ _).trans (hI u)
    have gW : BankAt P key W g := by
      intro u
      have := hn.lt u
      exact (Function.update_of_ne (by omega : key u+g ≠ key x+5*q) _ _).trans (hW u)
    have ht' := ht.frame (mem' := P) fun y hy _ => Function.update_of_ne (by omega) _ _
    obtain ⟨N,p',a',b',z',write,frame,tail⟩ := ih (i := i+2) (p := key x) (a := (I x).toNat)
      (b := (D x).toNat) (z := key x+5*q) (n := n+(I x).toNat)
      (m := m+(diff W I x).toNat) (c := c+(diff I W x).toNat)
      (by omega) (by omega)
      (ha.of_le (by have := bit_le (I x); omega))
      (hb.of_le (by have := bit_le (diff W I x); omega))
      (hc.of_le (by have := bit_le (diff I W x); omega)) ht' gI gW
    refine ⟨N,p',a',b',z',?_,?_,?_⟩
    · intro v hv
      by_cases h : v ∈ L
      · exact write v h
      obtain rfl := (List.mem_cons.mp hv).resolve_right h
      rw [frame (key v+5*q) (fun u hu he => h (hn.inj (Nat.add_right_cancel he) ▸ hu))]
      exact Function.update_self _ _ _
    · intro y hy
      rw [frame y (fun u hu => hy u (List.mem_cons_of_mem _ hu))]
      exact Function.update_of_ne (hy x (by simp)) _ _
    · rw [count_cons,count_cons,count_cons,← Nat.add_assoc n,← Nat.add_assoc m,
        ← Nat.add_assoc c,List.length_cons,
        show 14*(L.length+1)+1 = 14+(14*L.length+1) by omega]
      exact go.trans tail

def entry (M : Mem) (d : Indexed.Data V) (q g j : ℕ) : Bank :=
  ⟨M,8*q,8*q+2*d.vs.length,g,5*q,j,0,0,0,0,0,0,0⟩

def status (d : Indexed.Data V) (W : Mask V) (j : ℕ) (I : Mask V) :=
  flag j (d.card I).val (d.card (diff W I)).val (d.card (diff I W)).val

def ram (d : Indexed.Data V) := 14*d.vs.length+5

private theorem room (hv : d.vol ≤ q) : Fits (width q) (8*q+2*d.vs.length) := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have h := Slots.room hq (i := 0) (Nat.zero_le _)
  unfold Slots.stride at h
  unfold Indexed.Data.vol at hv
  exact h.of_le (by omega)

theorem bounded (hm : Words (width q) M) (hv : d.vol ≤ q)
    (hgap : g+q ≤ 3*q) (hj : j ≤ q)
    {y : State 15} {t : ℕ} (hr : Runs (width q) program ⟨0,(entry M d q g j).data⟩ y t) :
    y.data.Bounded (width q) := by
  have h := room hv
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  apply hr.bounded
  refine ⟨?_,hm⟩
  intro r
  fin_cases r <;> apply h.of_le <;> simp [entry,Bank.data] <;> omega

structure Prepared (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W : Mask V) (g j : ℕ) (I : Mask V) : Prop where
  out : BankAt N key (diff W I) (5*q)
  untouched : ∀ y, (∀ v, y ≠ key v+5*q) → N y = M y
  fits : Words (width q) N
  trace : ∃ p a b z, Run (width q) 0 (entry M d q g j) 14
    ⟨N,8*q+2*d.vs.length,8*q+2*d.vs.length,g,5*q,j,(d.card I).val,
      (d.card (diff W I)).val,(d.card (diff I W)).val,p,a,b,z⟩ (14*d.vs.length+1)

theorem prepare (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : q ≤ g) (hgap : g+q ≤ 3*q) (hj : j ≤ q)
    (hr : Block.HoldsList (8*q) (vertices key d) M)
    (hI : BankAt M key I 0) (hW : BankAt M key W g) :
    ∃ N, Prepared q M N key d W g j I := by
  obtain ⟨N,p',a',b',z',write,frame,run⟩ :=
    scan (j := j) (n := 0) (m := 0) (c := 0) (p := 0) (a := 0) (b := 0) (z := 0)
      d.vs hn hg hgap le_rfl rfl (room hv) ((room hv).of_le (by omega))
      ((room hv).of_le (by omega)) ((room hv).of_le (by omega)) hr hI hW
  refine ⟨N,fun v => write v (hd.verts.all v),fun y hy => frame y (fun v _ => hy v),
    (bounded hm hv hgap hj run).2,p',a',b',z',?_⟩
  simp only [Nat.zero_add] at run
  simp only [Indexed.Data.val_card]
  exact run

theorem Prepared.frame (h : Prepared q M N key d W g j I) (hn : Keys.Names key q) :
    Slots.WritesIn M N (5*q) (6*q) :=
  fun y hy => h.untouched y (fun v => by have := hn.lt v; omega)

theorem Prepared.halt (h : Prepared q M N key d W g j I) :
    ∃ t ≤ ram d, run (width q) program (ram d) ⟨0,(entry M d q g j).data⟩ =
      some (status d W j I,t) := by
  obtain ⟨p,a,b,z,go⟩ := h.trace
  let e := 8*q+2*d.vs.length
  let y : Bank := ⟨N,e,e,g,5*q,j,(d.card I).val,
    (d.card (diff W I)).val,(d.card (diff I W)).val,p,a,b,z⟩
  obtain ⟨t,ht,halt⟩ := finish y (width q)
  have le : 14*d.vs.length+1+t ≤ ram d := by unfold ram; omega
  exact ⟨_,le,run_mono (Executes.of_runs go halt).run_eq le⟩

/-- Decode exactly the live words of the output bank. -/
def stored (N : Mem) (q : ℕ) (key : V → ℕ) : Mask V :=
  fun v => decide (N (key v+5*q) = 1)

theorem Prepared.stored_eq (h : Prepared q M N key d W g j I) :
    stored N q key = diff W I := by
  funext v
  rw [stored,h.out v]
  cases diff W I v <;> rfl

variable [Fintype V] [DecidableEq V]

theorem inclusion (hd : d.Valid) (I W : Mask V) :
    (d.card (diff I W)).val = 0 ↔ (d.subset I W).val = true := by
  rw [hd.card,Indexed.read_diff,Finset.card_eq_zero,Finset.sdiff_eq_empty_iff_subset,
    hd.subset]

theorem classify (hd : d.Valid) (I W : Mask V) (j : ℕ) :
    status d W j I =
      if Indexed.read I ⊆ Indexed.read W ∧ (Indexed.read I).card ≤ j
      then (if (Indexed.read W \ Indexed.read I) = ∅ then 1 else 2) else 0 := by
  simp only [status,flag,hd.card,Indexed.read_diff,
    Finset.card_eq_zero,Finset.sdiff_eq_empty_iff_subset]

/-- The remaining indexed work. On a successful disjoint call the
answer is combined with I by the same materialization as in tryGuess. -/
def combine (d : Indexed.Data V) (I : Mask V) : Option (Mask V) → Code (Option (Mask V))
  | none => pure none
  | some Y => do
    let X ← d.materialize (Indexed.cup I Y)
    return some X

def resume (d : Indexed.Data V) (I R : Mask V) (j n answer : ℕ) :
    Code (Option (Mask V)) :=
  if answer = 0 then pure none
  else if answer = 1 then pure (some I)
  else do
    let H ← d.isolate I
    let z ← Indexed.oracleFree H R (j-n)
    combine d I z

def residual (d : Indexed.Data V) (W : Mask V) (j : ℕ) (I : Mask V) :=
  resume d I (diff W I) j (d.card I).val (status d W j I)

def charge (d : Indexed.Data V) (W : Mask V) (j : ℕ) (I : Mask V) :=
  ram d + (residual d W j I).time

theorem agreement (d : Indexed.Data V) (W : Mask V) (j : ℕ) (I : Mask V) (hd : d.Valid) :
    (d.tryGuess Indexed.oracleFree W j I).val = (residual d W j I).val ∧
    (d.tryGuess Indexed.oracleFree W j I).time =
      (if status d W j I = 0 then 4*d.vs.length+4 else 8*d.vs.length+8) +
        (residual d W j I).time := by
  simp only [Indexed.Data.tryGuess,Indexed.Code.val_bind,Indexed.Code.time_bind,
    Indexed.Data.time_subset,Indexed.Data.time_card,residual,status,flag,inclusion hd I W]
  by_cases h : (d.subset I W).val = true ∧ (d.card I).val ≤ j
  · simp only [if_pos h,Indexed.Code.val_bind,Indexed.Code.time_bind,
      Indexed.Data.time_card,Indexed.Data.time_materialize,hd.materialize]
    by_cases hm : (d.card (diff W I)).val = 0
    · simp only [if_pos hm,resume,one_ne_zero,if_false,if_true,Indexed.Code.time_pure]
      exact ⟨trivial,by omega⟩
    · simp only [if_neg hm,resume,show ¬(2:ℕ) = 0 by decide,show ¬(2:ℕ) = 1 by decide,
        if_false,Indexed.Code.val_bind,Indexed.Code.time_bind]
      have acc (a b c : ℕ) :
          2*d.vs.length+1+(2*d.vs.length+1+(2*d.vs.length+1+(2*d.vs.length+1+
            (a+(b+c+1)+1)+1)+1)+1)+1 = 8*d.vs.length+8+(a+(b+c+1)+1) := by omega
      cases hx : (Indexed.oracleFree (d.isolate I).val (diff W I) (j-(d.card I).val)).val with
      | none => exact ⟨rfl,acc _ _ (combine d I none).time⟩
      | some y => exact ⟨rfl,acc _ _ (combine d I (some y)).time⟩
  · simp only [if_neg h,resume,if_true,Indexed.Code.time_pure]
    exact ⟨trivial,by omega⟩

theorem charge_le (d : Indexed.Data V) (W : Mask V) (j : ℕ) (I : Mask V) (hd : d.Valid) :
    charge d W j I ≤ 4*(d.tryGuess Indexed.oracleFree W j I).time := by
  rw [charge,ram,(agreement d W j I hd).2]
  split <;> omega

/-- The continuation consumes the actual bank, count and halt result. -/
theorem Prepared.tryGuess (h : Prepared q M N key d W g j I) (hd : d.Valid) :
    ∃ (t answer : ℕ) (x : Bank),
      run (width q) program (ram d) ⟨0,(entry M d q g j).data⟩ = some (answer,t) ∧
      Run (width q) 0 (entry M d q g j) 14 x (14*d.vs.length+1) ∧
      x.mem = N ∧ x.count = (Indexed.read I).card ∧
      x.rest = (Indexed.read W \ Indexed.read I).card ∧
      x.bad = (Indexed.read I \ Indexed.read W).card ∧
      (d.tryGuess Indexed.oracleFree W j I).val =
        (resume d I (stored N q key) j x.count answer).val ∧
      t + (resume d I (stored N q key) j x.count answer).time ≤ charge d W j I ∧
      charge d W j I ≤ 4*(d.tryGuess Indexed.oracleFree W j I).time := by
  obtain ⟨t,ht,hr⟩ := h.halt
  obtain ⟨p,a,b,z,go⟩ := h.trace
  refine ⟨t,_,_,hr,go,rfl,hd.card I,?_,?_,?_,?_,charge_le _ _ _ _ hd⟩
  · exact (hd.card _).trans (by rw [Indexed.read_diff])
  · exact (hd.card _).trans (by rw [Indexed.read_diff])
  · rw [h.stored_eq]
    exact (agreement d W j I hd).1
  · rw [h.stored_eq]
    exact Nat.add_le_add_right ht _

end DFVS.Flat.GuessGuard
