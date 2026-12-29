import Slots
import DFVS.RamMedianBounds

/-!
# Scanning the mass histogram

A strict majority returns the current bin index immediately. If there
is no majority the cursor stops at n+1, which is also the return word
for a missing crossing. No memory cell changes during the scan.
-/
namespace DFVS.Flat.MedianScan
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words)
open RamMedian (advance fill)
variable {V : Type} {d : Indexed.Data V} {a : V → ℕ}
  {q w b i n r total s x y : ℕ} {M : Mem}

def cross (d : Indexed.Data V) (n : ℕ) (a : V → ℕ) : Option ℕ :=
  ((advance (fill d n a).val (d.vs.length+d.es.length))^[n+1] (0,none,0)).2.1

def encode (n : ℕ) (o : Option ℕ) := o.getD (n+1)

theorem cross_lt (h : cross d n a = some i) : i < n+1 :=
  (RamMedian.prefix_bounds d n a le_rfl).2.1 i h

theorem bound (d : Indexed.Data V) (n : ℕ) (a : V → ℕ) : encode n (cross d n a) ≤ n+1 := by
  cases h : cross d n a with
  | none => exact le_rfl
  | some i => exact (cross_lt h).le

theorem crossing (d : Indexed.Data V) (n : ℕ) (a : V → ℕ) :
    let bins := Recursive.histogram (n+1) (RamMedian.events d a)
    let mass := d.vs.length+d.es.length
    (cross d n a = none → 2*Recursive.cumulative bins (n+1) ≤ mass) ∧
    (∀ i, cross d n a = some i →
      i < n+1 ∧ 2*Recursive.cumulative bins i ≤ mass ∧ mass < 2*Recursive.cumulative bins (i+1)) := by
  unfold cross
  rw [RamMedian.fill_eq,RamMedian.scan_eq _ _ _ _ le_rfl]
  exact (Recursive.scan_spec _ _ _).2

/-- Registers 1 and 2 are the bin index and its address. Registers
3 and 4 hold the input mass and the exclusive bin limit. Register 5
holds the cumulative mass, and 6 is scratch. -/
def program : Program .standard 7 := [
  .branch (.eq 1 4) 8, .op (.load 6 2),
  .op (.bin .add 5 5 6), .op (.bin .add 6 5 5),
  .branch (.lt 3 6) 8, .op (.bin .add 1 1 0),
  .op (.bin .add 2 2 0), .jump 0, .halt 1]

theorem fixed : program.length = 9 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def regs (M : Mem) (i p total n s x : ℕ) : Data 7 := ⟨![1,i,p,total,n+1,s,x],M⟩

def entry (M : Mem) (d : Indexed.Data V) (b n : ℕ) : Data 7 :=
  regs M 0 b (d.vs.length+d.es.length) n 0 0

def cost (d : Indexed.Data V) (n : ℕ) (a : V → ℕ) :=
  match cross d n a with
  | none => 8*(n+1)+2
  | some i => 8*i+6

theorem cost_sharp (d : Indexed.Data V) (n : ℕ) (a : V → ℕ) :
    cost d n a ≤ 8*(n+1)+2 := by
  unfold cost
  cases he : cross d n a with
  | none => exact le_rfl
  | some i => have := cross_lt he; simp only; omega

theorem cost_le (d : Indexed.Data V) (n : ℕ) (a : V → ℕ) :
    cost d n a ≤ 20*(n+1)+2 := by
  have := cost_sharp d n a
  omega

private theorem add {pc : ℕ} {u v : Data 7} (dst j k : Fin 7) (r : ℕ)
    (hp : program[pc]? = some (.op (.bin .add dst j k)))
    (he : u.regs j + u.regs k = r) (hr : Fits w r) (hv : u.set dst r = v) :
    Next w program ⟨pc,u⟩ ⟨pc+1,v⟩ := by
  refine step_op (s := ⟨pc,u⟩) hp ?_
  rw [Op.eval_bin,BinOp.eval,he,Data.put_of_fits hr,hv]

/-- Fetch and accumulate a bin, then double the new sum. -/
private theorem read (hi : i ≤ n) (hy : M (b+i) = y) (hw : Fits w (2*(s+y))) :
    Runs w program ⟨0,regs M i (b+i) total n s x⟩
      ⟨4,regs M i (b+i) total n (s+y) (2*(s+y))⟩ 4 := by
  let u := regs M i (b+i) total n s x
  let v := regs M i (b+i) total n s y
  let z := regs M i (b+i) total n (s+y) y
  have h₀ : Next w program ⟨0,u⟩ ⟨1,u⟩ := by
    unfold Next
    rw [step_branch (c := .eq 1 4) (t := 8) rfl,
      if_neg (show ¬(Cond.eq 1 4).Holds u from show i ≠ n+1 by omega)]
  have h₁ : Next w program ⟨1,u⟩ ⟨2,v⟩ := by
    refine step_op (s := ⟨1,u⟩) (o := .load 6 2) rfl ?_
    rw [Op.eval_load]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext j; fin_cases j <;> first | rfl | exact hy
  have h₂ : Next w program ⟨2,v⟩ ⟨3,z⟩ := by
    refine add 5 5 6 (s+y) rfl rfl (hw.of_le (by omega)) ?_
    refine Data.ext ?_ rfl
    funext j; fin_cases j <;> rfl
  have h₃ : Next w program ⟨3,z⟩ ⟨4,regs M i (b+i) total n (s+y) (2*(s+y))⟩ := by
    refine add 6 5 5 (2*(s+y)) rfl (two_mul _).symm hw ?_
    refine Data.ext ?_ rfl
    funext j; fin_cases j <;> rfl
  exact .head _ _ _ _ h₀ (.head _ _ _ _ h₁ (.head _ _ _ _ h₂ (.single h₃)))

private theorem stop (h : total < x) :
    Next w program ⟨4,regs M i (b+i) total n s x⟩ ⟨8,regs M i (b+i) total n s x⟩ := by
  unfold Next
  rw [step_branch (c := .lt 3 6) (t := 8) rfl,
    if_pos (show (Cond.lt 3 6).Holds (regs M i (b+i) total n s x) from h)]

private theorem more (h : ¬total < x) (hw : Fits w (b+i+1)) :
    Runs w program ⟨4,regs M i (b+i) total n s x⟩
      ⟨0,regs M (i+1) (b+(i+1)) total n s x⟩ 4 := by
  let u := regs M i (b+i) total n s x
  let v := regs M (i+1) (b+i) total n s x
  let z := regs M (i+1) (b+(i+1)) total n s x
  have h₀ : Next w program ⟨4,u⟩ ⟨5,u⟩ := by
    unfold Next
    rw [step_branch (c := .lt 3 6) (t := 8) rfl,if_neg (show ¬(Cond.lt 3 6).Holds u from h)]
  have h₁ : Next w program ⟨5,u⟩ ⟨6,v⟩ := by
    refine add 1 1 0 (i+1) rfl rfl (hw.of_le (by omega)) ?_
    refine Data.ext ?_ rfl
    funext j; fin_cases j <;> rfl
  have h₂ : Next w program ⟨6,v⟩ ⟨7,z⟩ := by
    refine add 2 2 0 (b+i+1) rfl rfl hw ?_
    refine Data.ext ?_ rfl
    funext j; fin_cases j <;> rfl
  exact .head _ _ _ _ h₀ (.head _ _ _ _ h₁ (.head _ _ _ _ h₂ (.single (step_jump (t := 0) rfl))))


def partialScan (d : Indexed.Data V) (n : ℕ) (a : V → ℕ) (i : ℕ) :=
  (advance (fill d n a).val (d.vs.length+d.es.length))^[i] (0,none,0)

/-- A recorded crossing needs no additional RAM execution when the
indexed scan advances. Otherwise the machine must be at the next bin. -/
def Progress (w b n : ℕ) (M : Mem) (d : Indexed.Data V) (a : V → ℕ) (i : ℕ) : Prop :=
  match (partialScan d n a i).2.1 with
  | none => ∃ x, Runs w program ⟨0,entry M d b n⟩
      ⟨0,regs M i (b+i) (d.vs.length+d.es.length) n (partialScan d n a i).2.2 x⟩ (8*i)
  | some j => ∃ s x, Runs w program ⟨0,entry M d b n⟩
      ⟨8,regs M j (b+j) (d.vs.length+d.es.length) n s x⟩ (8*j+5)

theorem progress (hv : d.vol ≤ q) (hb : 14*q ≤ b) (hw : Fits w (b+n+1))
    (hz : ∀ i, i ≤ n → M (b+i) = (fill d n a).val i) (hi : i ≤ n+1) :
    Progress w b n M d a i := by
  induction i with
  | zero => exact ⟨0,.refl _⟩
  | succ i ih =>
    have hn : i ≤ n := by omega
    specialize ih (by omega)
    have h := RamMedian.prefix_bounds d n a (show i ≤ n+1 by omega)
    have hp : (partialScan d n a i).1 = i := h.1
    have fit : Fits w (2*((partialScan d n a i).2.2 + (fill d n a).val i)) :=
      hw.of_le (((h.2.2.2 hn).2).trans (by omega))
    have next : partialScan d n a (i+1) =
        advance (fill d n a).val (d.vs.length+d.es.length) (partialScan d n a i) :=
      Function.iterate_succ_apply' _ _ _
    unfold Progress at ih ⊢
    rw [next]
    simp only [advance,hp]
    cases he : (partialScan d n a i).2.1 with
    | some j =>
      rw [he] at ih
      exact ih
    | none =>
      rw [he] at ih
      obtain ⟨x,go⟩ := ih
      have scan := go.trans (read hn (hz i hn) fit)
      by_cases he : d.vs.length+d.es.length < 2*((partialScan d n a i).2.2 + (fill d n a).val i)
      · rw [if_pos he]
        exact ⟨_,_,scan.trans (.single (stop he))⟩
      · rw [if_neg he]
        refine ⟨2*((partialScan d n a i).2.2 + (fill d n a).val i),?_⟩
        rw [show 8*(i+1) = 8*i+4+4 by omega]
        exact scan.trans (more he (hw.of_le (by omega)))

theorem bounded {z : State 7} {t : ℕ} (hv : d.vol ≤ q) (hm : Words w M)
    (hb : 14*q ≤ b) (hw : Fits w (b+n+1)) (h : Runs w program ⟨0,entry M d b n⟩ z t) :
    z.data.Bounded w := by
  apply h.bounded
  refine ⟨?_,hm⟩
  unfold Indexed.Data.vol at hv
  intro j
  fin_cases j <;> apply hw.of_le <;> simp [entry,regs] <;> omega

structure Scanned (w b n : ℕ) (M : Mem) (d : Indexed.Data V) (a : V → ℕ) : Prop where
  start : (entry M d b n).Bounded w
  trace : ∃ y t, Runs w program ⟨0,entry M d b n⟩ y t ∧ y.data.mem = M ∧
    step w program y = .halt (encode n (cross d n a)) ∧ t+1 = cost d n a
  halt : run w program (cost d n a) ⟨0,entry M d b n⟩ =
    some (encode n (cross d n a),cost d n a)
  bound : encode n (cross d n a) ≤ n+1
  le : cost d n a ≤ 20*(n+1)+2

theorem execute (hv : d.vol ≤ q) (hm : Words w M) (hb : 14*q ≤ b) (hw : Fits w (b+n+1))
    (hz : ∀ i, i ≤ n → M (b+i) = (fill d n a).val i) :
    Scanned w b n M d a := by
  have hr := progress hv hb hw hz le_rfl
  have path : ∃ y t, Runs w program ⟨0,entry M d b n⟩ y t ∧ y.data.mem = M ∧
      step w program y = .halt (encode n (cross d n a)) ∧ t+1 = cost d n a := by
    unfold Progress at hr
    rw [show (partialScan d n a (n+1)).2.1 = cross d n a by rfl] at hr
    unfold cost
    cases he : cross d n a with
    | none =>
      rw [he] at hr
      obtain ⟨x,go⟩ := hr
      let z := regs M (n+1) (b+(n+1)) (d.vs.length+d.es.length) n (partialScan d n a (n+1)).2.2 x
      have done : Next w program ⟨0,z⟩ ⟨8,z⟩ := by
        unfold Next
        rw [step_branch (c := .eq 1 4) (t := 8) rfl,if_pos (by rfl)]
      exact ⟨_,_,go.trans (.single done),rfl,step_halt (s := ⟨8,z⟩) (i := 1) rfl,rfl⟩
    | some i =>
      rw [he] at hr
      obtain ⟨s,x,go⟩ := hr
      exact ⟨_,_,go,rfl,step_halt (s := ⟨8,regs M i (b+i) (d.vs.length+d.es.length) n s x⟩)
        (i := 1) rfl,rfl⟩
  refine ⟨bounded hv hm hb hw (.refl _),path,?_,bound d n a,cost_le d n a⟩
  obtain ⟨_,_,go,_,endp,eq⟩ := path
  rw [← eq]
  exact (Executes.of_runs go (Executes.halt endp)).run_eq

theorem Scanned.run_bound (h : Scanned w b n M d a) :
    run w program (20*(n+1)+2) ⟨0,entry M d b n⟩ =
      some (encode n (cross d n a),cost d n a) :=
  run_mono h.halt h.le


/-- The sentinel and all actual bin numbers have distinct decodings. -/
def decode (n r : ℕ) : Option ℕ := if r ≤ n then some r else none

theorem decode_cross (d : Indexed.Data V) (n : ℕ) (a : V → ℕ) :
    decode n (encode n (cross d n a)) = cross d n a := by
  cases he : cross d n a with
  | none => simp [decode,encode]
  | some i => simp [decode,encode,Nat.le_of_lt_succ (cross_lt he)]

/-- The two sides derived from the halted index coincide with the output
of the indexed median program, including both endpoint cases. -/
theorem pair_eq [DecidableEq V] (hd : d.Valid) (rank : Cut.Net.Node V → ℕ)
    (s t : Indexed.Mask (Cut.Net.Node V)) :
    let n := 2*d.vs.length+2
    let a := RamMedian.entry n rank s t
    RamMedian.pair n a (decode n (encode n (cross d n a))) =
      (RamMedian.program d rank s t).val := by
  simp only [decode_cross]
  simp only [RamMedian.program,Indexed.Code.val_bind,Indexed.Code.val_size,
    Indexed.Code.val_clock,Indexed.Code.val_pure,hd.materialize,cross,Prod.mk.eta]

end DFVS.Flat.MedianScan
