import GateLive
import MaskLoad
import DFVS.RamTicketWords

/-!
# Terminal selector on the word RAM

There is one external address, 41, for the witness subroutine. Return
to 12 with its Boolean result in register 11. No other instruction
reads a callback. The subset cardinality is maintained on carries.
-/
namespace DFVS.Flat.GateMachine
open Cslib.WordRAM
open Induce (Mem)
open Indexed (Mask Code zero)
open Slots (BankAt Words GraphAt width)

def program : Program .standard 17 := [
  -- 0. Size comparison and radix 4^p.
  .branch (.eq 7 8) 2, .jump 27, .op (.copy 11 9), .op (.copy 12 1),
  .branch (.eq 11 0) 9, .op (.bin .add 12 12 12), .op (.bin .add 12 12 12),
  .op (.bin .sub 11 11 1), .jump 4,
  -- 9. Count down over paths. A success consumes at most one rank.
  .branch (.eq 12 0) 27, .op (.bin .sub 12 12 1), .jump 41,
  .branch (.eq 11 0) 9, .branch (.eq 10 0) 27, .op (.bin .sub 10 10 1),
  .branch (.eq 10 0) 17, .jump 27,
  -- 17. Save the current subset using the vertex records.
  .op (.copy 4 15), .branch (.eq 4 16) 27, .op (.load 5 4),
  .op (.bin .add 6 5 13), .op (.load 6 6), .op (.bin .add 5 5 14),
  .op (.store 5 6), .op (.bin .add 4 4 1), .op (.bin .add 4 4 1), .jump 18,
  -- 27. Binary carry on the terminal list from the right.
  .op (.copy 4 3), .branch (.eq 4 2) 40, .op (.bin .sub 4 4 1),
  .op (.load 5 4), .op (.bin .add 5 5 13), .op (.load 6 5),
  .branch (.eq 6 0) 37, .op (.store 5 0), .op (.bin .sub 7 7 1), .jump 28,
  .op (.store 5 1), .op (.bin .add 7 7 1), .jump 0, .halt 1]

theorem fixed : program.length = 41 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Config where
  q : ℕ
  n : ℕ
  e : ℕ
  p : ℕ
  s : ℕ

structure Bank where
  mem : Mem
  i : ℕ
  x : ℕ
  y : ℕ
  c : ℕ
  k : ℕ
  u : ℕ
  v : ℕ

def Bank.data (b : Bank) (a : Config) : Data 17 :=
  ⟨![0,1,12*a.q,a.e,b.i,b.x,b.y,b.c,a.s,a.p,b.k,b.u,b.v,6*a.q,7*a.q,
     8*a.q,8*a.q+2*a.n],b.mem⟩

def atPC (a : Config) (pc : ℕ) (b : Bank) : State 17 := ⟨pc,b.data a⟩

abbrev Run (w : ℕ) (a : Config) (pc : ℕ) (b : Bank) (p : ℕ) (z : Bank) (t : ℕ) :=
  Runs w program (atPC a pc b) (atPC a p z) t

def Bank.put (z : Bank) (r : Fin 17) (v : ℕ) :=
  match r.val with
  | 4 => {z with i := v}
  | 5 => {z with x := v}
  | 6 => {z with y := v}
  | 7 => {z with c := v}
  | 10 => {z with k := v}
  | 11 => {z with u := v}
  | 12 => {z with v := v}
  | _ => z

def dest (r : Fin 17) : Prop := 4 ≤ r.val ∧ r.val ≤ 7 ∨ 10 ≤ r.val ∧ r.val ≤ 12

instance (r : Fin 17) : Decidable (dest r) := by unfold dest; infer_instance

theorem Bank.set (z : Bank) (a : Config) (r : Fin 17) (v : ℕ) (h : dest r) :
    (z.data a).set r v = (z.put r v).data a := by
  apply Data.ext
  · funext s
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) h) | (fin_cases s <;> rfl)
  · fin_cases r <;> rfl

variable {a : Config} {b z : Bank} {w pc p t : ℕ}

theorem load (r s : Fin 17) (v : ℕ) (hp : program[pc]? = some (.op (.load r s)))
    (hr : dest r) (hv : b.mem ((b.data a).regs s) = v)
    (go : Run w a (pc+1) (b.put r v) p z t) : Run w a pc b p z (t+1) := by
  refine go.head _ _ _ _ (step_op (s := atPC a pc b) hp ?_)
  change Op.eval _ _ (b.data a) = _
  rw [Op.eval_load,Bank.set _ _ _ _ hr,← hv]
  rfl

theorem copy (r s : Fin 17) (v : ℕ) (hp : program[pc]? = some (.op (.copy r s)))
    (hr : dest r) (hv : (b.data a).regs s = v)
    (go : Run w a (pc+1) (b.put r v) p z t) : Run w a pc b p z (t+1) := by
  refine go.head _ _ _ _ (step_op (s := atPC a pc b) hp ?_)
  change Op.eval _ _ (b.data a) = _
  rw [Op.eval_copy,Bank.set _ _ _ _ hr,hv]

theorem alu (o : BinOp) (r s l : Fin 17) (v : ℕ)
    (hp : program[pc]? = some (.op (.bin o r s l))) (hr : dest r)
    (hv : o.eval ((b.data a).regs s) ((b.data a).regs l) = v) (hf : Fits w v)
    (go : Run w a (pc+1) (b.put r v) p z t) : Run w a pc b p z (t+1) := by
  refine go.head _ _ _ _ (step_op (s := atPC a pc b) hp ?_)
  change Op.eval _ _ (b.data a) = _
  rw [Op.eval_bin,hv,Data.put_of_fits hf,Bank.set _ _ _ _ hr]

theorem save (r s : Fin 17) (v i : ℕ) (hp : program[pc]? = some (.op (.store r s)))
    (hi : (b.data a).regs r = i) (hv : (b.data a).regs s = v)
    (go : Run w a (pc+1) {b with mem := Function.update b.mem i v} p z t) :
    Run w a pc b p z (t+1) := by
  subst i v
  exact go.head _ _ _ _ (step_op (s := atPC a pc b) hp rfl)

theorem jump (i : ℕ) (hp : program[pc]? = some (.jump i))
    (go : Run w a i b p z t) : Run w a pc b p z (t+1) :=
  go.head _ _ _ _ (step_jump (s := atPC a pc b) hp)

theorem yes (c : Cond 17) (i : ℕ) (hp : program[pc]? = some (.branch c i))
    (h : c.Holds (b.data a)) (go : Run w a i b p z t) : Run w a pc b p z (t+1) := by
  refine go.head _ _ _ _ ?_
  unfold Next atPC
  rw [step_branch hp,if_pos h]

theorem no (c : Cond 17) (i : ℕ) (hp : program[pc]? = some (.branch c i))
    (h : ¬c.Holds (b.data a)) (go : Run w a (pc+1) b p z t) : Run w a pc b p z (t+1) := by
  refine go.head _ _ _ _ ?_
  unfold Next atPC
  rw [step_branch hp,if_neg h]

def digits (p j : ℕ) := max (2*p+1) ((j+1).log2+1)

def bits (q p j : ℕ) := max (width q) (digits p j)

theorem bits_le {h l p j : ℕ} (q : ℕ) (hp : p ≤ h+l)
    (hj : j+1 < 2^RamTicket.wordBits h l) :
    bits q p j ≤ max (width q) (RamTicket.wordBits h l) := by
  have lt := (Nat.log2_lt (show j+1 ≠ 0 by omega)).2 hj
  unfold bits digits RamTicket.wordBits at *
  omega

theorem radix_fit (q p j : ℕ) : Fits (bits q p j) (4^p) := by
  rw [Fits,show 4 = 2^2 by decide,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by unfold bits digits; omega)

theorem rank_fit (q p j : ℕ) : Fits (bits q p j) (j+1) :=
  (Nat.log2_lt (by omega : j+1 ≠ 0)).1 (by unfold bits digits; omega)

variable {V : Type} [DecidableEq V] [Fintype V] {key : V → ℕ} {d : Indexed.Data V}
  {W S T B : Mask V}

structure Ready (a : Config) (w : ℕ) (key : V → ℕ) (d : Indexed.Data V) : Prop where
  hd : d.Valid
  hn : Keys.Names key a.q
  hv : d.vol ≤ a.q
  hp : a.p ≤ 2*a.q
  hs : a.s ≤ a.p
  count : a.n = d.vs.length
  cursor : 12*a.q ≤ a.e ∧ a.e ≤ 13*a.q
  wide : width a.q ≤ w
  power : Fits w (4^a.p)

omit [Fintype V] [DecidableEq V] in
theorem Ready.fits (h : Ready a w key d) : Fits w (14*a.q) := by
  have hv := h.hv
  have hq : 0 < a.q := lt_of_lt_of_le (Nat.succ_pos _) hv
  exact ((NetMasks.room hq).of_le (by omega)).mono h.wide

def fee (d : Indexed.Data V) (W S T : Mask V) (p : ℕ) (B : Mask V) (j : ℕ) :=
  (GateWitness.meter d W S T p B j).charge (d.witness W S T p B j).time + (48*d.vs.length+9)

theorem fee_le (hd : d.Valid) (W S T : Mask V) (p : ℕ) (B : Mask V) (j : ℕ) :
    fee d W S T p B j + 6 ≤ 30*(d.witness W S T p B j).time := by
  have f := CutPath.side_paid hd W S T zero p j
  have e : 48*d.vs.length+9 + 6 ≤ CutPath.extra d := by unfold CutPath.extra; omega
  rw [fee,Nat.add_assoc,GateWitness.meter,Indexed.Data.witness,Code.time_bind]
  cases (d.side W S T zero p j).val with
  | none => exact (f.weaken (by omega) e).charge
  | some a =>
    simp only [Code.time_bind]
    apply CutPath.Paid.charge
    apply (f.add (GateWitness.check_paid d S B a)).weaken
    · unfold GateWitness.checkTime GateWitness.projected; omega
    · omega

/-- The sole call site exports a stored candidate and a path index.
The return port changes only memory and the Boolean answer register. -/
inductive Trace (w : ℕ) (a : Config) (key : V → ℕ) (d : Indexed.Data V)
    (W S T : Mask V) : ℕ → Bank → ℕ → Bank → ℕ → Prop where
  | run {pc p t : ℕ} {b z : Bank} (go : Run w a pc b p z t)
      (keep : Slots.Keep b.mem z.mem (8*a.q) (Pivot.base a.q)) : Trace w a key d W S T pc b p z t
  | call {b : Bank} {N : Mem} {B : Mask V}
      (go : GateLive.Computed a.q b.mem N key d W S T a.p B b.v)
      (h : MaskLoad.Setup a.q b.mem key d) :
      Trace w a key d W S T 41 b 12
        {b with mem := N, u := (d.witness W S T a.p B b.v).val.toNat}
        (fee d W S T a.p B b.v)
  | seq {i j k n m : ℕ} {b y z : Bank} (x : Trace w a key d W S T i b j y n)
      (r : Trace w a key d W S T j y k z m) : Trace w a key d W S T i b k z (n+m)

private theorem update_fits (hb : (b.data a).Bounded w) (N : Mem) (x : Bool) :
    ∀ r, Fits w (({b with mem := N, u := x.toNat}.data a).regs r) := by
  intro r
  have fit1 : Fits w 1 := hb.1 1
  have ok : Fits w x.toNat := by cases x; exact fits_zero _; exact fit1
  let y := {b with mem := N}
  change Fits w (((y.put 11 x.toNat).data a).regs r)
  rw [← Bank.set _ _ _ _ (by decide)]
  change Fits w (Function.update (y.data a).regs 11 x.toNat r)
  by_cases he : r = 11
  · rw [he,Function.update_self]; exact ok
  rw [Function.update_of_ne he]
  exact hb.1 r

theorem Trace.bounded (h : Trace w a key d W S T pc b p z t) (hw : width a.q ≤ w)
    (hb : (b.data a).Bounded w) : (z.data a).Bounded w := by
  induction h with
  | run go _ => exact go.bounded hb
  | @call b N B go _ =>
    refine ⟨?_,fun i => (go.words i).mono hw⟩
    exact update_fits hb _ _
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hb)

private theorem extend {P Q : Program .standard 17} {s y : State 17}
    (r : Runs w P s y t) : Runs w (P++Q) s y t := by
  induction r with
  | refl => exact .refl _
  | tail s t _ _ r ih =>
    apply ih.tail
    unfold Next step at r ⊢
    cases eq : P[s.pc]? with
    | none => simp [eq] at r
    | some i =>
      have hl := (List.getElem?_eq_some_iff.mp eq).choose
      rwa [List.getElem?_append_left hl]

/-- Plug a machine-code witness worker at address 41. The bound
includes all its calls, counting the actual instructions once. -/
theorem Trace.link {Q : Program .standard 17} (h : Trace w a key d W S T pc b p z t)
    (hw : width a.q ≤ w) (hb : (b.data a).Bounded w)
    (work : ∀ (x : Bank) (N : Mem) (B : Mask V),
      (x.data a).Bounded w → MaskLoad.Setup a.q x.mem key d →
      GateLive.Computed a.q x.mem N key d W S T a.p B x.v →
      ∃ n ≤ fee d W S T a.p B x.v, Runs w (program++Q)
        (atPC a 41 x) (atPC a 12 {x with mem := N, u := (d.witness W S T a.p B x.v).val.toNat}) n) :
    ∃ n ≤ t, Runs w (program++Q) (atPC a pc b) (atPC a p z) n := by
  induction h with
  | run go _ => exact ⟨_,le_rfl,extend go⟩
  | call go h => exact work _ _ _ hb h go
  | seq s _ ih₁ ih₂ =>
    obtain ⟨_,l,x⟩ := ih₁ hb
    obtain ⟨_,r,y⟩ := ih₂ (s.bounded hw hb)
    exact ⟨_,Nat.add_le_add l r,x.trans y⟩

end DFVS.Flat.GateMachine
