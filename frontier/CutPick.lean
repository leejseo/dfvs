import CutStage

/-!
# Pivot and branch on a physical minimum side

A scan in diagonal order stops at the first boundary vertex not in
the exclusion mask. One ticket bit chooses one of two stores.
-/
namespace DFVS.Flat.CutPick
open Cslib.WordRAM
open Induce (Mem)
open Slots (Keep GraphAt BankAt Words WritesIn width)
open Indexed (Mask cup single diff Code)
open Pivot (base)
open CutStage (Stable)
open private first_hit from DFVS.RamData

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {M N : Mem}
  {A K D : Mask V} {q w j i e k r u v : ℕ}

def program : Program .standard 11 := [
  .branch (.eq 3 4) 15, .op (.load 7 3), .op (.bin .add 3 3 2),
  .op (.bin .add 8 7 6), .op (.load 8 8), .op (.bin .add 9 7 5), .op (.load 9 9),
  .op (.bin .sub 8 8 9), .branch (.eq 8 0) 0, .branch (.eq 10 0) 13,
  .op (.bin .add 9 7 5), .op (.store 9 1), .halt 1,
  .op (.store 7 1), .halt 1, .halt 0]

theorem fixed : program.length = 16 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def regs (M : Mem) (q j i e k u v : ℕ) : Data 11 :=
  ⟨![0,1,2,i,e,5*q,base q,k,u,v,j%2],M⟩

def entry (M : Mem) (q j : ℕ) (d : Indexed.Data V) : State 11 :=
  ⟨0,regs M q j (8*q) (8*q+2*d.vs.length) 0 0 0⟩

def cost (d : Indexed.Data V) := 9*d.vs.length+4

private theorem eqRegs {x y : Data 11} (h : ∀ r, x.regs r = y.regs r)
    (m : x.mem = y.mem) : x = y := Data.ext (funext h) m

private theorem load {s t : Data 11} {pc : ℕ} (a b : Fin 11) (z : ℕ)
    (hp : program[pc]? = some (.op (.load a b))) (hz : s.mem (s.regs b) = z)
    (ht : s.set a z = t) : Next w program ⟨pc,s⟩ ⟨pc+1,t⟩ := by
  refine step_op (s := ⟨pc,s⟩) hp ?_
  rw [Op.eval_load,hz,ht]

private theorem alu {s t : Data 11} {pc : ℕ} (op : BinOp) (a b c : Fin 11) (z : ℕ)
    (hp : program[pc]? = some (.op (.bin op a b c))) (hz : op.eval (s.regs b) (s.regs c) = z)
    (hf : Fits w z) (ht : s.set a z = t) : Next w program ⟨pc,s⟩ ⟨pc+1,t⟩ := by
  refine step_op (s := ⟨pc,s⟩) hp ?_
  rw [Op.eval_bin,hz,Data.put_of_fits hf,ht]

private theorem visit (hi : i+2 ≤ e) (he : Fits w e)
    (hk : M i = k) (fa : Fits w (k+base q)) (fb : Fits w (k+5*q)) (x y : Bool)
    (ha : M (k+base q) = x.toNat) (hb : M (k+5*q) = y.toNat) (j r u v : ℕ) :
    Runs w program ⟨0,regs M q j i e r u v⟩
      ⟨8,regs M q j (i+2) e k (x && !y).toNat y.toNat⟩ 8 := by
  let z := regs M q j i e r u v
  have h0 : Next w program ⟨0,z⟩ ⟨1,z⟩ := by
    unfold Next
    rw [step_branch (c := .eq 3 4) (t := 15) rfl,
      if_neg (show ¬(Cond.eq 3 4).Holds z from show i ≠ e by omega)]
  refine Relation.RelatesInSteps.head _ _ _ _ h0 ?_
  refine .head _ ⟨2,regs M q j i e k u v⟩ _ _ (load 7 3 k rfl hk ?_) ?_
  · refine eqRegs ?_ rfl; intro s; fin_cases s <;> rfl
  refine .head _ ⟨3,regs M q j (i+2) e k u v⟩ _ _
    (alu .add 3 3 2 (i+2) rfl rfl (he.of_le hi) ?_) ?_
  · refine eqRegs ?_ rfl; intro s; fin_cases s <;> rfl
  refine .head _ ⟨4,regs M q j (i+2) e k (k+base q) v⟩ _ _
    (alu .add 8 7 6 (k+base q) rfl rfl fa ?_) ?_
  · refine eqRegs ?_ rfl; intro s; fin_cases s <;> rfl
  refine .head _ ⟨5,regs M q j (i+2) e k x.toNat v⟩ _ _
    (load 8 8 x.toNat rfl ha ?_) ?_
  · refine eqRegs ?_ rfl; intro s; fin_cases s <;> rfl
  refine .head _ ⟨6,regs M q j (i+2) e k x.toNat (k+5*q)⟩ _ _
    (alu .add 9 7 5 (k+5*q) rfl rfl fb ?_) ?_
  · refine eqRegs ?_ rfl; intro s; fin_cases s <;> rfl
  refine .head _ ⟨7,regs M q j (i+2) e k x.toNat y.toNat⟩ _ _
    (load 9 9 y.toNat rfl hb ?_) ?_
  · refine eqRegs ?_ rfl; intro s; fin_cases s <;> rfl
  refine .single (alu .sub 8 8 9 (x && !y).toNat rfl ?_ (he.of_le ?_) ?_)
  · cases x <;> cases y <;> rfl
  · cases (x && !y) <;> simp
    omega
  · refine eqRegs ?_ rfl; intro s; fin_cases s <;> rfl

def put (M : Mem) (q j : ℕ) (key : V → ℕ) : Option V → Mem
  | none => M
  | some v => Function.update M (if j%2 = 0 then key v else key v+5*q) 1

private theorem found (hb : Fits w (k+5*q)) (j i e v : ℕ) (M : Mem) :
    ∃ z t, Runs w program ⟨8,regs M q j i e k 1 v⟩ z t ∧
      z.data.mem = Function.update M (if j%2 = 0 then k else k+5*q) 1 ∧
      z.data.regs 7 = k ∧ step w program z = .halt 1 ∧ t+1 ≤ 5 := by
  let s := regs M q j i e k 1 v
  have hx : Next w program ⟨8,s⟩ ⟨9,s⟩ := by
    unfold Next
    rw [step_branch (c := .eq 8 0) (t := 0) rfl,
      if_neg (show ¬(Cond.eq 8 0).Holds s from show 1 ≠ 0 by decide)]
  split
  next hj =>
    have hy : Next w program ⟨9,s⟩ ⟨13,s⟩ := by
      unfold Next
      rw [step_branch (c := .eq 10 0) (t := 13) rfl,if_pos (show (Cond.eq 10 0).Holds s from hj)]
    let z : State 11 := ⟨14,regs (Function.update M k 1) q j i e k 1 v⟩
    have hz : Next w program ⟨13,s⟩ z :=
      step_op (s := ⟨13,s⟩) (o := .store 7 1) rfl rfl
    exact ⟨z,3,.head _ _ _ _ hx (.head _ _ _ _ hy (.single hz)),rfl,rfl,
      step_halt (s := z) (i := 1) rfl,by decide⟩
  next hj =>
    have hy : Next w program ⟨9,s⟩ ⟨10,s⟩ := by
      unfold Next
      rw [step_branch (c := .eq 10 0) (t := 13) rfl,if_neg (show ¬(Cond.eq 10 0).Holds s from hj)]
    let y := regs M q j i e k 1 (k+5*q)
    have add : Next w program ⟨10,s⟩ ⟨11,y⟩ := by
      refine alu .add 9 7 5 (k+5*q) rfl rfl hb (eqRegs ?_ rfl)
      intro a; fin_cases a <;> rfl
    let z : State 11 := ⟨12,regs (Function.update M (k+5*q) 1) q j i e k 1 (k+5*q)⟩
    have hz : Next w program ⟨11,y⟩ z :=
      step_op (s := ⟨11,y⟩) (o := .store 9 1) rfl rfl
    exact ⟨z,4,.head _ _ _ _ hx (.head _ _ _ _ hy (.head _ _ _ _ add (.single hz))),rfl,rfl,
      step_halt (s := z) (i := 1) rfl,by decide⟩
private theorem scan (hn : Keys.Names key q) (hw : Fits w (base q+q)) (he : Fits w e)
    (L : List V) (hl : i+2*L.length = e)
    (hg : Block.HoldsList i (Induce.words key (Induce.diag L)) M)
    (ha : BankAt M key K (base q)) (hb : BankAt M key D (5*q)) (j r u v : ℕ) :
    let x := L.find? (diff K D)
    ∃ z t, Runs w program ⟨0,regs M q j i e r u v⟩ z t ∧
      z.data.mem = put M q j key x ∧ (∀ y, x = some y → z.data.regs 7 = key y) ∧
      step w program z = .halt x.isSome.toNat ∧ t+1 ≤ 9*L.length+4 := by
  induction L generalizing i r u v with
  | nil =>
    have eq : i = e := by simpa using hl
    let s := regs M q j i e r u v
    have go : Next w program ⟨0,s⟩ ⟨15,s⟩ := by
      unfold Next
      rw [step_branch (c := .eq 3 4) (t := 15) rfl,if_pos (show (Cond.eq 3 4).Holds s from eq)]
    exact ⟨_,1,.single go,rfl,by simp,step_halt (s := ⟨15,s⟩) (i := 0) rfl,by simp⟩
  | cons a L ih =>
    obtain ⟨hk,_,rest⟩ := (Block.holdsList_cons_iff.mp hg).imp_right Block.holdsList_cons_iff.mp
    rw [List.length_cons,Nat.mul_succ] at hl
    have h := hn.lt a
    have low := Pivot.low (show 0 < q by omega)
    have fw := hw.of_le (show key a+5*q ≤ base q+q by omega)
    have go := visit (by omega) he hk (hw.of_le (by omega)) fw (K a) (D a) (ha a) (hb a) j r u v
    change Runs w program _ ⟨8,regs M q j (i+2) e (key a) (diff K D a).toNat (D a).toNat⟩ 8 at go
    dsimp only
    rw [List.find?_cons,List.length_cons]
    cases bit : diff K D a
    · rw [bit] at go
      let s := regs M q j (i+2) e (key a) 0 (D a).toNat
      have skip : Next w program ⟨8,s⟩ ⟨0,s⟩ := by
        unfold Next
        rw [step_branch (c := .eq 8 0) (t := 0) rfl,if_pos (by rfl)]
      obtain ⟨z,t,tail,mem,reg,stop,len⟩ := ih (by omega) rest (key a) 0 (D a).toNat
      exact ⟨_,_,go.trans (.head _ _ _ _ skip tail),mem,reg,stop,by omega⟩
    · rw [bit] at go
      obtain ⟨z,t,hit,mem,reg,stop,len⟩ := found fw j (i+2) e (D a).toNat M
      exact ⟨_,_,go.trans hit,mem,by simpa using reg,stop,by omega⟩

def pivot (d : Indexed.Data V) (K D : Mask V) := (d.find (diff K D)).val

structure Picked (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (K D : Mask V) (j : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  frame : WritesIn M N 0 (6*q)
  write : N = put M q j key (pivot d K D)
  initial : (entry M q j d).data.Bounded (width q)
  trace : ∃ z t, Runs (width q) program (entry M q j d) z t ∧
    z.data.mem = N ∧ (∀ y, pivot d K D = some y → z.data.regs 7 = key y) ∧
    step (width q) program z = .halt (pivot d K D).isSome.toNat ∧ t+1 ≤ cost d

theorem Picked.halt (h : Picked q M N key d K D j) :
    ∃ t ≤ cost d, run (width q) program (cost d) (entry M q j d) =
      some ((pivot d K D).isSome.toNat,t) := by
  obtain ⟨z,t,go,_,_,stop,len⟩ := h.trace
  exact ⟨_,len,run_mono (Executes.of_runs go (Executes.halt stop)).run_eq len⟩

theorem execute (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (ha : BankAt M key K (base q)) (hb : BankAt M key D (5*q)) (j : ℕ) :
    ∃ N, Picked q M N key d K D j := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw : Fits (width q) (base q+q) := (NetMasks.room hq).of_le (by unfold base; omega)
  have low := Pivot.low hq
  have he : Fits (width q) (8*q+2*d.vs.length) :=
    hw.of_le (by unfold Indexed.Data.vol at hv; omega)
  have hi : (entry M q j d).data.Bounded (width q) := by
    refine ⟨?_,hm⟩
    intro i
    fin_cases i <;> apply hw.of_le <;> simp [entry,regs] <;> unfold Indexed.Data.vol at hv <;> omega
  obtain ⟨z,t,go,mem,reg,stop,len⟩ := scan hn hw he d.vs rfl hg.diagonal ha hb j 0 0 0
  have eq : d.vs.find? (diff K D) = pivot d K D := by
    rw [pivot,Indexed.Data.find,Code.val_back,first_hit]
  rw [eq] at mem reg stop
  have frame : WritesIn M z.data.mem 0 (6*q) := by
    intro a h
    rw [mem]
    cases pivot d K D with
    | none => rfl
    | some v =>
      rw [put]
      have := hn.lt v
      exact Function.update_of_ne (by split <;> omega) _ _
  exact ⟨_,(go.bounded hi).2,Block.HoldsList.frame hg (fun _ l _ => frame _ (.inr (by omega))),
    frame,mem,hi,z,t,go,rfl,reg,stop,len⟩

variable [DecidableEq V]

theorem Picked.child (h : Picked q M N key d K D j) (hn : Keys.Names key q)
    (ha : BankAt M key A 0) (hb : BankAt M key D (5*q))
    {v : V} (hp : pivot d K D = some v) :
    BankAt N key (if j%2 = 0 then cup (single v) A else A) 0 ∧
    BankAt N key (if j%2 = 0 then D else cup (single v) D) (5*q) := by
  rw [h.write,hp,put]
  have hv := hn.lt v
  have eq (a : V) (X : Mask V) (b : ℕ) (hx : BankAt M key X b) :
      Function.update M (key v+b) 1 (key a+b) = (cup (single v) X a).toNat := by
    by_cases he : a = v
    · subst a; simp [cup,single]
    rw [Function.update_of_ne (fun e => he (hn.inj (Nat.add_right_cancel e))),hx]
    simp [cup,single,he]
  split
  · exact ⟨fun a => eq a A 0 ha,fun a => (Function.update_of_ne (by omega) _ _).trans (hb a)⟩
  · exact ⟨fun a => (Function.update_of_ne (by have := hn.lt a; omega) _ _).trans (ha a),
      fun a => eq a D _ hb⟩

end DFVS.Flat.CutPick
