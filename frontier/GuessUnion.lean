import GuessGuard

/-!
# Materializing a successful guess from two memory banks

The intersection I is at base zero. A disjoint answer Y is read at
its own base b. For immediate success set b to zero, so both loads
read I. Only diagonal keys are visited and every other word survives.
-/
namespace DFVS.Flat.GuessUnion
open Cslib.WordRAM
open Induce (Mem vertices)
open Slots (BankAt Words WritesIn)
open Indexed (Mask Code cup)

/-- The cursor and limit occupy registers 1 and 2. The second input and
output offsets are in 3 and 4. Registers 5 through 7 are scratch, and
0 and 8 contain the stride two and success value one. -/
def program : Program .standard 9 := [
  .branch (.eq 1 2) 10, .op (.load 5 1), .op (.bin .add 1 1 0),
  .op (.load 6 5), .op (.bin .add 7 5 3), .op (.load 7 7),
  .op (.bin .or 6 6 7), .op (.bin .add 5 5 4), .op (.store 5 6),
  .jump 0, .halt 8]

theorem fixed : program.length = 11 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  b : ℕ
  c : ℕ
  addr : ℕ
  x : ℕ
  y : ℕ

def Bank.data (z : Bank) : Data 9 :=
  ⟨![2,z.i,z.e,z.b,z.c,z.addr,z.x,z.y,1],z.mem⟩

private def Bank.put (z : Bank) (r : Fin 9) (v : ℕ) :=
  match r.val with
  | 1 => {z with i := v}
  | 5 => {z with addr := v}
  | 6 => {z with x := v}
  | 7 => {z with y := v}
  | _ => z

private theorem Bank.set (z : Bank) (r : Fin 9) (v : ℕ)
    (hr : r.val = 1 ∨ 5 ≤ r.val ∧ r.val ≤ 7) :
    z.data.set r v = (z.put r v).data := by
  apply Data.ext
  · funext s
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) hr) | (fin_cases s <;> rfl)
  · fin_cases r <;> rfl

abbrev Run (w pc : ℕ) (z : Bank) (p : ℕ) (u : Bank) (t : ℕ) :=
  Runs w program ⟨pc,z.data⟩ ⟨p,u.data⟩ t

variable {w pc p t : ℕ} {z u : Bank}

private theorem load (a b : Fin 9) (v : ℕ) (hp : program[pc]? = some (.op (.load a b)))
    (ha : a.val = 1 ∨ 5 ≤ a.val ∧ a.val ≤ 7) (hv : z.mem (z.data.regs b) = v)
    (r : Run w (pc+1) (z.put a v) p u t) : Run w pc z p u (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,z.data⟩) hp ?_)
  rw [Op.eval_load,Bank.set _ _ _ ha,← hv]
  rfl

private theorem alu (op : BinOp) (a b c : Fin 9) (v : ℕ)
    (hp : program[pc]? = some (.op (.bin op a b c)))
    (ha : a.val = 1 ∨ 5 ≤ a.val ∧ a.val ≤ 7)
    (hv : op.eval (z.data.regs b) (z.data.regs c) = v) (hw : Fits w v)
    (r : Run w (pc+1) (z.put a v) p u t) : Run w pc z p u (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,z.data⟩) hp ?_)
  rw [Op.eval_bin,hv,Data.put_of_fits hw,Bank.set _ _ _ ha]

private theorem save (r : Run w 9 {z with mem := Function.update z.mem z.addr z.x} p u t) :
    Run w 8 z p u (t+1) :=
  r.head _ _ _ _ (step_op (s := ⟨8,z.data⟩) (o := .store 5 6) rfl rfl)

variable {M N : Mem} {i e b c a x y k q : ℕ}

private theorem record (s r : Bool) (hi : i+2 ≤ e) (he : Fits w e)
    (hk : M i = k) (hs : M k = s.toNat) (hr : M (k+b) = r.toNat)
    (hb : Fits w (k+b)) (hc : Fits w (k+c)) :
    Run w 0 ⟨M,i,e,b,c,a,x,y⟩ 0
      ⟨Function.update M (k+c) (s || r).toNat,i+2,e,b,c,k+c,(s || r).toNat,r.toNat⟩ 10 := by
  let z : Bank := ⟨M,i,e,b,c,a,x,y⟩
  have go : Run w 0 z 1 z 1 := by
    refine .single ?_
    unfold Next
    rw [step_branch (s := ⟨0,z.data⟩) (c := .eq 1 2) (t := 10) rfl,
      if_neg (show ¬(Cond.eq 1 2).Holds z.data from (show i ≠ e by omega))]
  have hor : BinOp.or.eval s.toNat r.toNat = (s || r).toNat := by
    cases s <;> cases r <;> rfl
  have hw : Fits w (s || r).toNat :=
    he.of_le (by cases h : (s || r) <;> simp; omega)
  refine go.trans (m := 9) ?_
  refine load 5 1 k rfl (by decide) hk ?_
  refine alu .add 1 1 0 (i+2) rfl (by decide) rfl (he.of_le hi) ?_
  refine load 6 5 s.toNat rfl (by decide) hs ?_
  refine alu .add 7 5 3 (k+b) rfl (by decide) rfl hb ?_
  refine load 7 7 r.toNat rfl (by decide) hr ?_
  refine alu .or 6 6 7 (s || r).toNat rfl (by decide) hor hw ?_
  refine alu .add 5 5 4 (k+c) rfl (by decide) rfl hc ?_
  refine save ?_
  exact .single (step_jump (t := 0) rfl)

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {I Y : Mask V}

private theorem scan (L : List V) (hn : Keys.Names key q) (nd : L.Nodup)
    (hb : b+q ≤ c ∨ c+q ≤ b) (hc : q ≤ c) (hi : c+q ≤ i)
    (lim : i+2*L.length = e) (he : Fits w e) (hw : Fits w (b+q))
    (hr : Block.HoldsList i (Induce.words key (Induce.diag L)) M)
    (hI : BankAt M key I 0) (hY : BankAt M key Y b) :
    ∃ z : Bank, Run w 0 ⟨M,i,e,b,c,a,x,y⟩ 10 z (10*L.length+1) ∧
      (∀ v ∈ L, z.mem (key v+c) = (cup I Y v).toNat) ∧
      ∀ u, (∀ v ∈ L, u ≠ key v+c) → z.mem u = M u := by
  induction L generalizing M i a x y with
  | nil =>
    have : i = e := by simpa using lim
    subst i
    let z : Bank := ⟨M,e,e,b,c,a,x,y⟩
    refine ⟨z,.single ?_,by simp,fun _ _ => rfl⟩
    unfold Next
    rw [step_branch (s := ⟨0,z.data⟩) (c := .eq 1 2) (t := 10) rfl,
      if_pos (show (Cond.eq 1 2).Holds z.data from rfl)]
  | cons v L ih =>
    obtain ⟨nv,nd⟩ := List.nodup_cons.mp nd
    rw [List.length_cons] at lim
    obtain ⟨hk,_,tail⟩ := (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have hv := hn.lt v
    have go := record (a := a) (x := x) (y := y) (b := b) (c := c) (I v) (Y v)
      (by omega) he hk (hI v) (hY v) (hw.of_le (by omega)) (he.of_le (by omega))
    let P := Function.update M (key v+c) (cup I Y v).toNat
    have hI' : BankAt P key I 0 := by
      intro u
      have := hn.lt u
      exact (Function.update_of_ne (by omega : key u+0 ≠ key v+c) _ _).trans (hI u)
    have hY' : BankAt P key Y b := by
      intro u
      have := hn.lt u
      exact (Function.update_of_ne (by omega : key u+b ≠ key v+c) _ _).trans (hY u)
    have ht := tail.frame (mem' := P) fun u hu _ => Function.update_of_ne (by omega) _ _
    obtain ⟨z,run,out,frame⟩ := ih (i := i+2) (a := key v+c) (x := (cup I Y v).toNat)
      (y := (Y v).toNat) nd (by omega) (by omega) ht hI' hY'
    refine ⟨z,?_,?_,?_⟩
    · rw [List.length_cons,show 10*(L.length+1)+1 = 10+(10*L.length+1) by omega]
      exact go.trans run
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · rw [frame (key u+c) (fun v hv he => nv (hn.inj (Nat.add_right_cancel he) ▸ hv))]
        exact Function.update_self _ _ _
      exact out u hu
    · intro u hu
      rw [frame u (fun x hx => hu x (List.mem_cons_of_mem _ hx))]
      exact Function.update_of_ne (hu v (by simp)) _ _

def entry (M : Mem) (d : Indexed.Data V) (q b c : ℕ) : Bank :=
  ⟨M,8*q,8*q+2*d.vs.length,b,c,0,0,0⟩

def cost (d : Indexed.Data V) := 10*d.vs.length+2

structure Written (w q b c : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (I Y : Mask V) : Prop where
  words : Words w N
  frame : WritesIn M N c (c+q)
  untouched : ∀ u, (∀ v, u ≠ key v+c) → N u = M u
  out : BankAt N key (cup I Y) c
  initial : (entry M d q b c).data.Bounded w
  trace : ∃ z : Bank, Run w 0 (entry M d q b c) 10 z (10*d.vs.length+1) ∧ z.mem = N
  halt : run w program (cost d) ⟨0,(entry M d q b c).data⟩ = some (1,cost d)

theorem Written.bounded (h : Written w q b c M N key d I Y) {z : State 9} {t : ℕ}
    (r : Runs w program ⟨0,(entry M d q b c).data⟩ z t) : z.data.Bounded w :=
  r.bounded h.initial

/-- Both sources can occupy the same bank, and the destination can be
anywhere between the first input bank and the graph, away from Y. -/
theorem execute_of_fits (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words w M) (hb : b+q ≤ c ∨ c+q ≤ b) (hc : q ≤ c) (hi : c+q ≤ 8*q)
    (hw : Fits w (10*q)) (hy : Fits w (b+q))
    (hr : Block.HoldsList (8*q) (vertices key d) M)
    (hI : BankAt M key I 0) (hY : BankAt M key Y b) :
    ∃ N, Written w q b c M N key d I Y := by
  unfold Indexed.Data.vol at hv
  have he : Fits w (8*q+2*d.vs.length) := hw.of_le (by omega)
  have initial : (entry M d q b c).data.Bounded w := by
    refine ⟨?_,hm⟩
    have hi' : Fits w (8*q) := hw.of_le (by omega)
    have h2 : Fits w 2 := hw.of_le (by omega)
    have hb' : Fits w b := hy.of_le (by omega)
    have hc' : Fits w c := hw.of_le (by omega)
    have ho : Fits w 1 := hw.of_le (by omega)
    intro r
    fin_cases r <;> first | exact hi' | exact h2 | exact hb' | exact hc' | exact he | exact ho | exact fits_zero _
  obtain ⟨z,go,out,fr⟩ := scan (a := 0) (x := 0) (y := 0) d.vs hn hd.verts.nodup
    hb hc hi rfl he hy hr hI hY
  have stop : step w program ⟨10,z.data⟩ = .halt 1 :=
    step_halt (i := 8) (s := ⟨10,z.data⟩) rfl
  exact ⟨z.mem,(go.bounded initial).2,fun u hu => fr u (fun v _ => by have := hn.lt v; omega),
    fun u h => fr u (fun v _ => h v),fun v => out v (hd.verts.all v),initial,⟨z,go,rfl⟩,
    (Executes.of_runs go (Executes.halt stop)).run_eq⟩

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words w M) (hb : 10*q ≤ b) (hc : 3*q ≤ c) (hi : c+q ≤ 4*q)
    (hw : Fits w (b+q)) (hr : Block.HoldsList (8*q) (vertices key d) M)
    (hI : BankAt M key I 0) (hY : BankAt M key Y b) :
    ∃ N, Written w q b c M N key d I Y :=
  execute_of_fits hd hn hv hm (.inr (by omega)) (by omega) (by omega)
    (hw.of_le (by omega)) hw hr hI hY

theorem immediate (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (Slots.width q) M) (hc : 3*q ≤ c) (hi : c+q ≤ 4*q)
    (hr : Block.HoldsList (8*q) (vertices key d) M) (hI : BankAt M key I 0) :
    ∃ N, Written (Slots.width q) q 0 c M N key d I I ∧ BankAt N key I c := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have h := Slots.room hq (i := 0) (Nat.zero_le _)
  unfold Slots.stride at h
  obtain ⟨N,ok⟩ := execute_of_fits (c := c) hd hn hv hm (.inl (by omega))
    (by omega) (by omega) (h.of_le (by omega)) (h.of_le (by omega)) hr hI hI
  refine ⟨N,ok,?_⟩
  intro v
  simpa only [cup,Bool.or_self] using ok.out v

/-- Identify the final memory with a bank replacement, including holes. -/
theorem Written.memory (h : Written w q b c M N key d I Y) (hd : d.Valid)
    (hn : Keys.Names key q) : N = Slots.put M c q key d (cup I Y) := by
  have ho : Fits w 1 := h.initial.1 8
  have put := (Slots.put_spec (w := w) h.initial.2 ho hd hn c (cup I Y)).1
  funext z
  by_cases hit : ∃ v, z = key v+c
  · obtain ⟨v,rfl⟩ := hit
    exact (h.out v).trans (put v).symm
  rw [h.untouched z (fun v e => hit ⟨v,e⟩)]
  symm
  apply if_neg
  rintro ⟨lo,_,a⟩
  obtain ⟨v,_,hk⟩ := List.any_eq_true.mp a
  have := eq_of_beq hk
  exact hit ⟨v,by omega⟩

variable [DecidableEq V]

theorem Written.combine (h : Written w q b c M N key d I Y) (hd : d.Valid) :
    (GuessGuard.combine d I (some Y)).val = some (fun v => decide (N (key v+c) = 1)) := by
  simp only [GuessGuard.combine,Code.val_bind,Code.val_pure,hd.materialize]
  congr 1
  funext v
  rw [h.out v]
  cases cup I Y v <;> rfl

theorem combine_time (d : Indexed.Data V) (I Y : Mask V) :
    (GuessGuard.combine d I (some Y)).time = 2*d.vs.length+3 := by
  simp only [GuessGuard.combine,Code.time_bind,Code.time_pure,Indexed.Data.time_materialize]

theorem cost_le (d : Indexed.Data V) (I Y : Mask V) :
    cost d ≤ 5*(GuessGuard.combine d I (some Y)).time := by
  rw [combine_time,cost]; omega

variable [Fintype V]

/-- A passing guess also has room for a copy in the immediate case,
even if one retains the entire indexed continuation in the bound. -/
theorem success_le (hd : d.Valid) (W : Mask V) (j : ℕ) (I : Mask V)
    (hs : GuessGuard.status d W j I ≠ 0) :
    GuessGuard.charge d W j I + cost d ≤ 3*(d.tryGuess Indexed.oracleFree W j I).time := by
  rw [GuessGuard.charge,GuessGuard.ram,cost,(GuessGuard.agreement d W j I hd).2,if_neg hs]
  omega

end DFVS.Flat.GuessUnion
