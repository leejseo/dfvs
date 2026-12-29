import Slots

/-!
# Removing repeated arcs in input order

The standard input has three header words followed by the arc endpoints.
Keep the first occurrence of each ordered pair. The output starts just
after the input. The initially zero part of RAM supplies the mark table.
-/
namespace DFVS.Flat.Dedup
open Cslib.WordRAM
open Induce (Mem)
open InitControl (endpoints)
open Slots (width Words)

variable {n m k q w B i e p a b c d s t : ℕ} {M N : Mem}
  {es xs : List (Fin n × Fin n)} {x y : Data 13}

def input (es : List (Fin n × Fin n)) (k : ℕ) :=
  n :: es.length :: min k n :: endpoints es

def cost (m l : ℕ) := 10*m+7*l+14

/-- Registers 0,1,3 are constants. Registers 2,4,5 hold n, the input
end and the table base. Registers 6,7,8 hold two cursors and the count.
Registers 9 through 12 hold the pair, its address and the old mark. -/
def program : Program .standard 13 := [
  .op (.const 1 1), .op (.load 2 1), .op (.const 3 2), .op (.load 4 3),
  .op (.bin .add 5 2 4), .op (.bin .add 5 5 1), .op (.const 6 16),
  .op (.bin .mul 5 6 5), .op (.bin .add 4 4 4), .op (.const 6 4),
  .op (.bin .add 4 6 4), .op (.copy 7 4),
  -- 12. Read the next pair and test its mark.
  .branch (.eq 6 4) 29, .op (.load 9 6), .op (.bin .add 6 6 1),
  .op (.load 10 6), .op (.bin .add 6 6 1), .op (.bin .mul 11 9 2),
  .op (.bin .add 11 11 10), .op (.bin .add 11 11 5), .op (.load 12 11),
  .branch (.eq 12 1) 12,
  -- 22. Mark, append and count.
  .op (.store 11 1), .op (.store 7 9), .op (.bin .add 7 7 1),
  .op (.store 7 10), .op (.bin .add 7 7 1), .op (.bin .add 8 8 1),
  .jump 12, .halt 8]

theorem fixed : program.length = 30 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def regs (M : Mem) (n e B i p s a b c d : ℕ) : Data 13 :=
  ⟨![0,1,n,2,e,B,i,p,s,a,b,c,d],M⟩

private abbrev Run (w i : ℕ) (x : Data 13) (j : ℕ) (y : Data 13) (t : ℕ) :=
  Runs w program ⟨i,x⟩ ⟨j,y⟩ t

variable {l : ℕ} {z : State 13}
private theorem assign {d : Data 13} (r : Fin 13) (v : ℕ)
    (h : program[i]? = some (.op (.const r v))) (fit : Fits w v)
    (g : Runs w program ⟨i+1,d.set r v⟩ z l) : Runs w program ⟨i,d⟩ z (l+1) :=
  g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h (Data.put_of_fits fit))

private theorem get {d : Data 13} (r a : Fin 13) (v : ℕ)
    (h : program[i]? = some (.op (.load r a))) (hv : d.mem (d.regs a) = v)
    (g : Runs w program ⟨i+1,d.set r v⟩ z l) : Runs w program ⟨i,d⟩ z (l+1) := by
  subst v
  exact g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h rfl)

private theorem copyReg {d : Data 13} (r a : Fin 13)
    (h : program[i]? = some (.op (.copy r a)))
    (g : Runs w program ⟨i+1,d.set r (d.regs a)⟩ z l) : Runs w program ⟨i,d⟩ z (l+1) :=
  g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h rfl)

private theorem calcWord {d : Data 13} (op : BinOp) (r a b : Fin 13) (v : ℕ)
    (h : program[i]? = some (.op (.bin op r a b)))
    (hv : op.eval (d.regs a) (d.regs b) = v) (fit : Fits w v)
    (g : Runs w program ⟨i+1,d.set r v⟩ z l) : Runs w program ⟨i,d⟩ z (l+1) := by
  subst v
  exact g.head _ _ _ _ (step_op (s := ⟨i,d⟩) h (Data.put_of_fits fit))

private theorem last {d e : Data 13} (h : ∀ z, d.regs z = e.regs z) (hm : d.mem = e.mem) :
    Runs w program ⟨i,d⟩ ⟨i,e⟩ 0 := by
  rw [Data.ext (funext h) hm]
  exact .refl _


private theorem store (r u : Fin 13) (h : program[i]? = some (.op (.store r u)))
    (g : Run w (i+1) (x.write (x.regs r) (x.regs u)) e y t) : Run w i x e y (t+1) :=
  g.head _ _ _ _ (step_op (s := ⟨i,x⟩) h rfl)

private theorem skip (u v : Fin 13) (j : ℕ) (h : program[i]? = some (.branch (.eq u v) j))
    (hne : x.regs u ≠ x.regs v) (g : Run w (i+1) x e y t) : Run w i x e y (t+1) := by
  refine g.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨i,x⟩) h,if_neg (show ¬(Cond.eq u v).Holds x from hne)]

private theorem test (u v : Fin 13) (h : program[i]? = some (.branch (.eq u v) e))
    (heq : x.regs u = x.regs v) : Run w i x e x 1 := by
  apply Relation.RelatesInSteps.single
  unfold Next
  rw [step_branch (s := ⟨i,x⟩) h,if_pos (show (Cond.eq u v).Holds x from heq)]

private theorem setup (es : List (Fin n × Fin n)) (k : ℕ)
    (hw : Fits w (16*(n+es.length+1))) :
    Runs w program (State.init (input es k))
      ⟨12,regs (Data.init (r := 13) (input es k)).mem n (4+2*es.length)
        (16*(n+es.length+1)) 4 (4+2*es.length) 0 0 0 0 0⟩ 12 := by
  refine assign 1 1 rfl (hw.of_le (by omega)) ?_
  refine get 2 1 n rfl rfl ?_
  refine assign 3 2 rfl (hw.of_le (by omega)) ?_
  refine get 4 3 es.length rfl rfl ?_
  refine calcWord .add 5 2 4 (n+es.length) rfl rfl (hw.of_le (by omega)) ?_
  refine calcWord .add 5 5 1 (n+es.length+1) rfl rfl (hw.of_le (by omega)) ?_
  refine assign 6 16 rfl (hw.of_le (by omega)) ?_
  refine calcWord .mul 5 6 5 (16*(n+es.length+1)) rfl rfl hw ?_
  refine calcWord .add 4 4 4 (2*es.length) rfl (two_mul _).symm (hw.of_le (by omega)) ?_
  refine assign 6 4 rfl (hw.of_le (by omega)) ?_
  refine calcWord .add 4 6 4 (4+2*es.length) rfl rfl (hw.of_le (by omega)) ?_
  refine copyReg 7 4 rfl ?_
  refine last ?_ rfl
  intro u
  fin_cases u <;> rfl

def addr (B : ℕ) (z : Fin n × Fin n) := z.1.val*n+z.2.val+B

theorem addr_lt (B : ℕ) (z : Fin n × Fin n) : addr B z < B+n*n := by
  have h := Nat.mul_le_mul_right n z.1.isLt
  rw [Nat.succ_mul] at h
  unfold addr
  omega

theorem addr_inj (B n : ℕ) : Function.Injective (addr (n := n) B) := by
  intro z y h
  unfold addr at h
  have a : z.1.val = y.1.val := by
    rcases lt_trichotomy z.1.val y.1.val with hz|hz|hz
    · have := Nat.mul_le_mul_right n hz
      rw [Nat.succ_mul] at this
      omega
    · exact hz
    · have := Nat.mul_le_mul_right n hz
      rw [Nat.succ_mul] at this
      omega
  rw [a] at h
  exact Prod.ext (Fin.ext a) (Fin.ext (by omega))

private theorem fetch (z : Fin n × Fin n) (hi : i+2 ≤ e) (he : e ≤ B)
    (hw : Fits w (B+n*n)) (hu : M i = z.1.val) (hv : M (i+1) = z.2.val) :
    Run w 12 (regs M n e B i p s a b c d) 21
      (regs M n e B (i+2) p s z.1.val z.2.val (addr B z) (M (addr B z))) 9 := by
  have ha := addr_lt B z
  unfold addr at ha
  refine skip 6 4 29 rfl (show i ≠ e by omega) ?_
  refine get 9 6 z.1.val rfl hu ?_
  refine calcWord .add 6 6 1 (i+1) rfl rfl (hw.of_le (by omega)) ?_
  refine get 10 6 z.2.val rfl hv ?_
  refine calcWord .add 6 6 1 (i+2) rfl rfl (hw.of_le (by omega)) ?_
  refine calcWord .mul 11 9 2 (z.1.val*n) rfl rfl (hw.of_le (by omega)) ?_
  refine calcWord .add 11 11 10 (z.1.val*n+z.2.val) rfl rfl (hw.of_le (by omega)) ?_
  refine calcWord .add 11 11 5 (addr B z) rfl rfl (hw.of_le (addr_lt B z).le) ?_
  refine get 12 11 (M (addr B z)) rfl rfl ?_
  refine last ?_ rfl
  intro u
  fin_cases u <;> rfl

private def emitMem (M : Mem) (B p : ℕ) (z : Fin n × Fin n) :=
  Induce.storePair (Function.update M (addr B z) 1) p z.1.val z.2.val

private theorem emit (z : Fin n × Fin n) (hp : Fits w (p+2)) (hs : Fits w (s+1)) :
    Run w 21 (regs M n e B i p s z.1.val z.2.val (addr B z) 0) 12
      (regs (emitMem M B p z) n e B i (p+2) (s+1) z.1.val z.2.val (addr B z) 0) 8 := by
  refine skip 12 1 12 rfl (by decide : (0:ℕ) ≠ 1) ?_
  refine store 11 1 rfl ?_
  refine store 7 9 rfl ?_
  refine calcWord .add 7 7 1 (p+1) rfl rfl (hp.of_le (by omega)) ?_
  refine store 7 10 rfl ?_
  refine calcWord .add 7 7 1 (p+2) rfl rfl hp ?_
  refine calcWord .add 8 8 1 (s+1) rfl rfl hs ?_
  refine Relation.RelatesInSteps.head _ _ _ _ (step_jump (s := ⟨28,_⟩)
    (p := program) (t := 12) rfl) ?_
  refine last ?_ rfl
  intro u
  fin_cases u <;> rfl

private def Marked (M : Mem) (B : ℕ) (seen : List (Fin n × Fin n)) :=
  ∀ z, M (addr B z) = (decide (z ∈ seen)).toNat

private theorem mark {seen : List (Fin n × Fin n)} (h : Marked M B seen)
    (hp : p+2 ≤ B) (z : Fin n × Fin n) : Marked (emitMem M B p z) B (z::seen) := by
  intro y
  have hle : B ≤ addr B y := Nat.le_add_left _ _
  rw [emitMem,Induce.storePair,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
  by_cases he : y = z
  · subst y; simp
  rw [Function.update_of_ne ((addr_inj B n).ne he),h]
  simp [he]

private theorem below (z : Fin n × Fin n) (hp : p ≤ B) {u : ℕ} (hu : u < p) :
    emitMem M B p z u = M u := by
  have : B ≤ addr B z := Nat.le_add_left _ _
  rw [emitMem,Induce.storePair,Function.update_of_ne (by omega),
    Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

/-- With any list of previously seen pairs, emit exactly the new pairs
from the remaining input and leave the output prefix intact. -/
private theorem scan (es seen : List (Fin n × Fin n)) (hm : Marked M B seen)
    (hr : Block.HoldsList i (endpoints es) M) (hi : i+2*es.length = e)
    (he : e ≤ p) (hp : p+2*es.length ≤ B) (hs : s ≤ p) (hw : Fits w (B+n*n)) :
    ∃ xs : List (Fin n × Fin n), ∃ N a' b' c' d',
      xs.Nodup ∧ (∀ z, z ∈ xs ↔ z ∈ es ∧ z ∉ seen) ∧ xs.length ≤ es.length ∧
      (∀ u, u < p → N u = M u) ∧ Block.HoldsList p (endpoints xs) N ∧
      Run w 12 (regs M n e B i p s a b c d) 29
        (regs N n e B e (p+2*xs.length) (s+xs.length) a' b' c' d')
        (10*es.length+7*xs.length+1) := by
  induction es generalizing seen M i p s a b c d with
  | nil =>
    have : i = e := by simpa using hi
    subst i
    exact ⟨[],M,a,b,c,d,by simp,by simp,le_rfl,fun _ _ => rfl,
      Block.holdsList_nil _ _,test 6 4 rfl rfl⟩
  | cons z es ih =>
    rw [List.length_cons] at hi hp
    obtain ⟨hu,hv,ht⟩ := (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have step := fetch (a := a) (b := b) (c := c) (d := d) (p := p) (s := s)
      (e := e) z (by omega) (by omega) hw hu hv
    by_cases hz : z ∈ seen
    · rw [hm z,decide_eq_true hz] at step
      have skip := step.trans (test (e := 12) 12 1 rfl rfl)
      obtain ⟨xs,N,u,v,r,t,nd,mem,len,pre,out,go⟩ := ih (s := s) (a := z.1.val)
        (b := z.2.val) (c := addr B z) (d := 1) seen hm ht (by omega) he (by omega) hs
      refine ⟨xs,N,u,v,r,t,nd,?_,by simp; omega,pre,out,?_⟩
      · intro y
        rw [mem,List.mem_cons]
        by_cases h : y = z <;> simp [h,hz]
      rw [List.length_cons,show 10*(es.length+1)+7*xs.length+1 =
        10+(10*es.length+7*xs.length+1) by omega]
      exact skip.trans go
    rw [hm z,decide_eq_false hz] at step
    have write := step.trans (emit z (hw.of_le (by omega)) (hw.of_le (by omega)))
    let P := emitMem M B p z
    have ht' := ht.frame (mem' := P) (fun u _ h => below z (by omega)
      (by rw [InitControl.endpoints_length] at h; omega))
    obtain ⟨xs,N,u,v,r,t,nd,mem,len,pre,out,go⟩ := ih (p := p+2) (s := s+1)
      (a := z.1.val) (b := z.2.val) (c := addr B z) (d := 0)
      (z::seen) (mark hm (by omega) z) ht' (by omega) (by omega) (by omega) (by omega)
    refine ⟨z::xs,N,u,v,r,t,?_,?_,by simpa using len,?_,?_,?_⟩
    · exact List.nodup_cons.mpr ⟨fun h => (mem z |>.mp h).2 (by simp),nd⟩
    · intro y
      rw [List.mem_cons,mem,List.mem_cons,List.mem_cons]
      by_cases h : y = z <;> simp [h,hz]
    · intro u hu
      exact (pre u (by omega)).trans (below z (by omega) hu)
    · rw [endpoints,Block.holdsList_cons_iff,Block.holdsList_cons_iff,
        pre p (by omega),pre (p+1) (by omega)]
      exact ⟨by simp [emitMem,Induce.storePair],by simp [emitMem,Induce.storePair],out⟩
    rw [List.length_cons,List.length_cons,show p+2*(xs.length+1) = p+2+2*xs.length by omega,
      show s+(xs.length+1) = s+1+xs.length by omega,
      show 10*(es.length+1)+7*(xs.length+1)+1 = 17+(10*es.length+7*xs.length+1) by omega]
    exact write.trans go

theorem room (n m : ℕ) :
    let q := n+m+1
    Fits (width q) (16*q+n*n) := by
  intro q
  have hq : 0 < q := Nat.succ_pos _
  have hn : n ≤ q := by unfold q; omega
  have h := Nat.mul_self_le_mul_self hn
  have hh : q ≤ q*q := Nat.le_mul_of_pos_left q hq
  apply (Slots.room hq (le_refl (2*q))).of_le
  unfold Slots.stride
  rw [show 2*q*(14*q) = 28*(q*q) by ring]
  omega

def memory (es : List (Fin n × Fin n)) (k : ℕ) := (Data.init (r := 13) (input es k)).mem

theorem input_fits (es : List (Fin n × Fin n)) (k : ℕ) :
    InputFits (width (n+es.length+1)) (input es k) := by
  have hw := room n es.length
  constructor
  · apply hw.of_le
    simp only [input,List.length_cons,InitControl.endpoints_length]
    omega
  intro v hv
  simp only [input,List.mem_cons] at hv
  apply hw.of_le
  have small : ∀ l : List (Fin n × Fin n), v ∈ endpoints l → v < n := by
    intro l
    induction l with
    | nil => simp [endpoints]
    | cons e l ih =>
      simp only [endpoints,List.mem_cons]
      rintro (rfl|rfl|h)
      · exact e.1.isLt
      · exact e.2.isLt
      exact ih h
  rcases hv with h|h|h|h
  · omega
  · omega
  · omega
  have := small es h
  omega

private theorem clear (es : List (Fin n × Fin n)) (k : ℕ) :
    Marked (memory es k) (16*(n+es.length+1)) ([] : List (Fin n × Fin n)) := by
  intro z
  have h : 16*(n+es.length+1) ≤ addr (16*(n+es.length+1)) z := Nat.le_add_left _ _
  generalize addr (16*(n+es.length+1)) z = u at *
  cases u with
  | zero => omega
  | succ u =>
    have hl : (input es k).length ≤ u := by
      simp only [input,List.length_cons,InitControl.endpoints_length]; omega
    rw [memory,Data.init_mem_succ,List.getD_eq_getElem?_getD,List.getElem?_eq_none hl]
    simp

theorem input_block (es : List (Fin n × Fin n)) (k : ℕ) :
    Block.HoldsList 4 (endpoints es) (memory es k) := by
  intro z
  change memory es k (4+z.val) = (endpoints es)[z.val]
  rw [memory,show 4+z.val = z.val+1+1+1+1 by omega,Data.init_mem_succ,
    List.getD_eq_getElem?_getD,input,List.getElem?_cons_succ,List.getElem?_cons_succ,
    List.getElem?_cons_succ,List.getElem?_eq_getElem z.isLt]
  rfl

theorem bounded {r : State 13}
    (go : Runs (width (n+es.length+1)) program (State.init (input es k)) r t) :
    r.data.Bounded (width (n+es.length+1)) := go.bounded_init (input_fits es k)

structure Prepared (es : List (Fin n × Fin n)) (k : ℕ)
    (xs : List (Fin n × Fin n)) (N : Mem) : Prop where
  trace : let q := n+es.length+1
          let e := 4+2*es.length
          ∃ a b c d, Runs (width q) program (State.init (input es k))
            ⟨29,regs N n e (16*q) e (e+2*xs.length) xs.length a b c d⟩
            (cost es.length xs.length-1)
  output : Block.HoldsList (4+2*es.length) (endpoints xs) N
  preserved : ∀ z, z < 4+2*es.length → N z = memory es k z
  header : N 1 = n ∧ N 2 = es.length ∧ N 3 = min k n
  length : xs.length ≤ es.length

theorem Prepared.words (h : Prepared es k xs N) : Words (width (n+es.length+1)) N := by
  obtain ⟨_,_,_,_,r⟩ := h.trace
  exact (bounded r).2

theorem Prepared.halt (h : Prepared es k xs N) :
    run (width (n+es.length+1)) program (cost es.length xs.length) (State.init (input es k)) =
      some (xs.length,cost es.length xs.length) := by
  obtain ⟨a,b,c,d,r⟩ := h.trace
  let q := n+es.length+1
  let e := 4+2*es.length
  let y := regs N n e (16*q) e (e+2*xs.length) xs.length a b c d
  have hh : step (width q) program ⟨29,y⟩ = .halt xs.length :=
    step_halt (s := ⟨29,y⟩) (i := 8) rfl
  have hr := (Executes.of_runs r (Executes.halt hh)).run_eq
  rwa [Nat.sub_add_cancel (show 1 ≤ cost es.length xs.length by unfold cost; omega)] at hr

theorem cost_le {l : ℕ} (n : ℕ) (hl : l ≤ m) : cost m l ≤ 64*(n+m+1) := by
  unfold cost; omega

theorem Prepared.cost_le (h : Prepared es k xs N) :
    cost es.length xs.length ≤ 64*(n+es.length+1) := DFVS.Flat.Dedup.cost_le n h.length

theorem execute (es : List (Fin n × Fin n)) (k : ℕ) :
    ∃ xs N, Prepared es k xs N ∧ xs.Nodup ∧ (∀ z, z ∈ xs ↔ z ∈ es) ∧ xs.length ≤ es.length := by
  have hw := room n es.length
  obtain ⟨xs,N,a,b,c,d,hnd,hmem,len,frame,out,go⟩ :=
    scan (a := 0) (b := 0) (c := 0) (d := 0) (s := 0) es [] (clear es k)
      (input_block es k) rfl le_rfl (by omega) (Nat.zero_le _) hw
  refine ⟨xs,N,⟨?_,out,frame,?_,len⟩,hnd,?_,len⟩
  · refine ⟨a,b,c,d,?_⟩
    simp only [Nat.zero_add] at go
    rw [show cost es.length xs.length - 1 =
      12+(10*es.length+7*xs.length+1) by unfold cost; omega]
    exact (setup es k (hw.of_le (Nat.le_add_right _ _))).trans go
  · exact ⟨frame _ (by omega),frame _ (by omega),frame _ (by omega)⟩
  intro z
  simp [hmem]

end DFVS.Flat.Dedup
