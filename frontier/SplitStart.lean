import Store
import DFVS.RamDivide

/-!
# Sparse masks and branch control at the start of a split

The first pass writes a zero at every live key of the parent. At PC 5
the caller supplies the pivot flag and key in two registers.
The remaining instructions either reject, prepare three empty masks,
or supply the initial masks and counter of the indexed rounds.
-/

namespace DFVS.Flat.SplitStart

open Cslib.WordRAM
open Induce (Mem Marks)
open Function (update)

/-- The first three registers are zero, one and two. Registers 3 to 7
hold the cursor, end of vertex records, start of vertex records, bank
size and budget. Registers 8 and 9 take the pivot flag and key. Two
scratch registers and the round counter occupy positions 10 to 12. -/
def program : Program .standard 13 := [
  .branch (.eq 3 4) 5, .op (.load 10 3), .op (.store 10 0),
  .op (.bin .add 3 3 2), .jump 0,
  .branch (.eq 8 0) 7, .branch (.eq 7 0) 23, .op (.copy 3 5),
  -- 8. Write the flag to B and zero to S at every live key.
  .branch (.eq 3 4) 16, .op (.load 10 3),
  .op (.bin .add 11 10 6), .op (.store 11 8),
  .op (.bin .add 11 11 6), .op (.store 11 0),
  .op (.bin .add 3 3 2), .jump 8,
  -- 16. For a cycle, move the pivot from B to S and start k+1 rounds.
  .branch (.eq 8 0) 24, .op (.bin .add 11 9 6), .op (.store 11 0),
  .op (.bin .add 11 11 6), .op (.store 11 1),
  .op (.bin .add 12 7 1), .halt 12, .halt 0, .halt 1]

theorem fixed : program.length = 25 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

variable {V : Type}

/-- Instructions before and after the pivot routine, including the final halt. -/
def ram (n k : ℕ) (o : Option V) :=
  match o with
  | none => 13*n+6
  | some _ => if k = 0 then 5*n+4 else 13*n+12

def status (k : ℕ) (o : Option V) :=
  match o with
  | none => 1
  | some _ => if k = 0 then 0 else k+1

def masks [DecidableEq V] (k : ℕ) (v : V) : Indexed.Division V :=
  ⟨Indexed.single v,Indexed.zero,Indexed.diff Indexed.one (Indexed.single v),k⟩

section Charge
open Indexed
variable [Fintype V] [DecidableEq V] {d : Indexed.Data V}

def answer (d : Indexed.Data V) (k : ℕ) : Option (Division V) :=
  match (d.pivot zero).val with
  | none => some ⟨zero,zero,zero,k⟩
  | some v => if k = 0 then none else
      some (d.rounds v k (k+1) (single v) (diff one (single v))).val

def residual (d : Indexed.Data V) (k : ℕ) :=
  (d.pivot zero).time +
  match (d.pivot zero).val with
  | none => 0
  | some v => if k = 0 then 0 else
      (d.rounds v k (k+1) (single v) (diff one (single v))).time

def charge (d : Indexed.Data V) (k : ℕ) :=
  ram d.vs.length k (d.pivot zero).val + residual d k

theorem agreement (hd : d.Valid) (k : ℕ) : answer d k = (d.split k).val := by
  simp only [answer,Indexed.Data.split,Code.val_bind,hd.materialize]
  cases (d.pivot zero).val with
  | none => rfl
  | some v => by_cases h : k = 0 <;> simp [h,hd.materialize]

theorem indexed_time (hd : d.Valid) (k : ℕ) :
    (d.split k).time = residual d k +
      (if (d.pivot zero).val.isSome && k != 0 then 6*d.vs.length+9 else 2*d.vs.length+4) := by
  simp only [residual,Indexed.Data.split,Code.time_bind,hd.materialize,
    Indexed.Data.time_materialize]
  cases (d.pivot zero).val with
  | none => simp; omega
  | some v =>
    by_cases h : k = 0
    · simp [h]; omega
    · simp [h,hd.materialize,Code.time_bind,Indexed.Data.time_materialize]; omega

theorem charge_le (hd : d.Valid) (k : ℕ) : charge d k ≤ 7*(d.split k).time := by
  rw [charge,indexed_time hd k]
  cases (d.pivot zero).val with
  | none => simp [ram]; omega
  | some v => by_cases h : k = 0 <;> simp [h,ram] <;> omega

end Charge

structure Bank where
  mem : Mem
  i : ℕ
  stop : ℕ
  R : ℕ
  k : ℕ
  flag : ℕ
  pivot : ℕ
  x : ℕ
  y : ℕ
  count : ℕ

def Bank.data (z : Bank) : Data 13 :=
  ⟨![0,1,2,z.i,z.stop,8*z.R,z.R,z.k,z.flag,z.pivot,z.x,z.y,z.count],z.mem⟩

def entry (M : Mem) (d : Indexed.Data V) (R k : ℕ) : Bank :=
  ⟨M,8*R,8*R+2*d.vs.length,R,k,0,0,0,0,0⟩

def reply (z : Bank) (key : V → ℕ) (o : Option V) : Bank :=
  {z with flag := o.isSome.toNat, pivot := (o.map key).getD 0}

abbrev Run (w pc : ℕ) (x : Bank) (j : ℕ) (y : Bank) (t : ℕ) :=
  Runs w program ⟨pc,x.data⟩ ⟨j,y.data⟩ t

variable {w i e a b c R k q pc j t : ℕ} {x y : Bank} {M N : Mem}
    {key : V → ℕ} {d : Indexed.Data V}

def Ready [DecidableEq V] (M : Mem) (R : ℕ) (key : V → ℕ)
    (d : Indexed.Data V) (k : ℕ) (o : Option V) : Prop :=
  match o with
  | none => Store.Parent M R key d ⟨Indexed.zero,Indexed.zero,Indexed.zero,k⟩
  | some v => if k = 0 then Marks M key Indexed.zero 0 (8*R)
      else Store.Parent M R key d (masks k v)

/-- The first run stops just before the pivot response. The second one
uses that response and ends at a halt with the specified result word. -/
structure Produces [Fintype V] [DecidableEq V] (w : ℕ) (M N : Mem)
    (key : V → ℕ) (d : Indexed.Data V) (R k : ℕ) : Prop where
  path : ∃ z y pc t,
    Run w 0 (entry M d R k) 5 z (5*d.vs.length+1) ∧
    Marks z.mem key Indexed.zero 0 (8*R) ∧
    Block.HoldsList (8*R) (Induce.pack key d) z.mem ∧
    Run w 5 (reply z key (d.pivot Indexed.zero).val) pc y t ∧
    step w program ⟨pc,y.data⟩ = .halt (status k (d.pivot Indexed.zero).val) ∧
    y.mem = N ∧ (5*d.vs.length+1) + t + 1 = ram d.vs.length k (d.pivot Indexed.zero).val
  ready : Ready N R key d k (d.pivot Indexed.zero).val
  frame : ∀ z, 3*R ≤ z → N z = M z
  graph : Block.HoldsList (8*R) (Induce.pack key d) N


private def Bank.put (z : Bank) (r : Fin 13) (v : ℕ) : Bank :=
  match r.val with
  | 3 => {z with i := v}
  | 8 => {z with flag := v}
  | 9 => {z with pivot := v}
  | 10 => {z with x := v}
  | 11 => {z with y := v}
  | 12 => {z with count := v}
  | _ => z

private theorem Bank.set (z : Bank) (r : Fin 13) (v : ℕ)
    (hr : r.val = 3 ∨ 8 ≤ r.val) : z.data.set r v = (z.put r v).data := by
  apply Data.ext
  · funext u
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) hr) | (fin_cases u <;> rfl)
  · fin_cases r <;> rfl

private theorem jump (n : ℕ) (h : program[pc]? = some (.jump n))
    (r : Run w n x j y t) : Run w pc x j y (t+1) :=
  r.head _ _ _ _ (step_jump (s := ⟨pc,x.data⟩) h)

private theorem yes (cond : Cond 13) (n : ℕ) (h : program[pc]? = some (.branch cond n))
    (hc : cond.Holds x.data) (r : Run w n x j y t) : Run w pc x j y (t+1) := by
  refine r.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) h,if_pos hc]

private theorem no (cond : Cond 13) (n : ℕ) (h : program[pc]? = some (.branch cond n))
    (hc : ¬cond.Holds x.data) (r : Run w (pc+1) x j y t) : Run w pc x j y (t+1) := by
  refine r.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨pc,x.data⟩) h,if_neg hc]

private theorem fetch (v : ℕ) (h : program[pc]? = some (.op (.load 10 3)))
    (hv : x.mem x.i = v) (r : Run w (pc+1) {x with x := v} j y t) :
    Run w pc x j y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) h ?_)
  rw [Op.eval_load,Bank.set _ _ _ (by decide),← hv]
  rfl

private theorem save (a b : Fin 13) (u v : ℕ) (h : program[pc]? = some (.op (.store a b)))
    (ha : x.data.regs a = u) (hb : x.data.regs b = v)
    (r : Run w (pc+1) {x with mem := update x.mem u v} j y t) : Run w pc x j y (t+1) := by
  subst u v
  exact r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) h rfl)

private theorem add (a b c : Fin 13) (v : ℕ)
    (h : program[pc]? = some (.op (.bin .add a b c))) (ha : a.val = 3 ∨ 8 ≤ a.val)
    (hv : x.data.regs b + x.data.regs c = v) (hw : Fits w v)
    (r : Run w (pc+1) (x.put a v) j y t) : Run w pc x j y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) h ?_)
  change x.data.put w a (x.data.regs b + x.data.regs c) = _
  rw [hv,Data.put_of_fits hw,Bank.set _ _ _ ha]

private theorem rewind (h : program[pc]? = some (.op (.copy 3 5)))
    (r : Run w (pc+1) {x with i := 8*x.R} j y t) : Run w pc x j y (t+1) := by
  refine r.head _ _ _ _ (step_op (s := ⟨pc,x.data⟩) h ?_)
  rw [Op.eval_copy,Bank.set _ _ _ (by decide)]
  rfl

private def atPC (second : Bool) := if second then 8 else 0
private def stride (second : Bool) := if second then 8 else 5

private def write (second : Bool) (M : Mem) (R u f : ℕ) :=
  if second then update (update M (u+R) f) (u+2*R) 0 else update M u 0

variable {u f p : ℕ} {second : Bool}

private theorem record (second : Bool) (hu : u < R) (hR : 8*R ≤ i) (he : i+2 ≤ e)
    (hw : Fits w e) (hm : M i = u) :
    ∃ y, Run w (atPC second) ⟨M,i,e,R,k,f,p,a,b,0⟩ (atPC second)
      ⟨write second M R u f,i+2,e,R,k,f,p,u,y,0⟩ (stride second) := by
  have ne : i ≠ e := by omega
  cases second with
  | false =>
    refine ⟨b,?_⟩
    refine no (.eq 3 4) 5 rfl ne ?_
    refine fetch u rfl hm ?_
    refine save 10 0 u 0 rfl rfl rfl ?_
    refine add 3 3 2 (i+2) rfl (by decide) rfl (hw.of_le he) ?_
    exact jump 0 rfl (.refl _)
  | true =>
    refine ⟨u+2*R,?_⟩
    refine no (.eq 3 4) 16 rfl ne ?_
    refine fetch u rfl hm ?_
    refine add 11 10 6 (u+R) rfl (by decide) rfl (hw.of_le (by omega)) ?_
    refine save 11 8 (u+R) f rfl rfl rfl ?_
    refine add 11 11 6 (u+2*R) rfl (by decide) (show u+R+R = u+2*R by omega)
      (hw.of_le (by omega)) ?_
    refine save 11 0 (u+2*R) 0 rfl rfl rfl ?_
    refine add 3 3 2 (i+2) rfl (by decide) rfl (hw.of_le he) ?_
    exact jump 8 rfl (.refl _)


private def touches (second : Bool) (R u z : ℕ) : Prop :=
  if second then z = u+R ∨ z = u+2*R else z = u

private def values (second : Bool) (N : Mem) (R u f : ℕ) : Prop :=
  if second then N (u+R) = f ∧ N (u+2*R) = 0 else N u = 0

private structure Painted (second : Bool) (M N : Mem) (R f : ℕ) (key : V → ℕ)
    (vs : List V) : Prop where
  here : ∀ v ∈ vs, values second N R (key v) f
  elsewhere : ∀ z, (∀ v ∈ vs, ¬touches second R (key v) z) → N z = M z

variable {vs : List V}

private theorem Painted.cons (hk : ∀ v, key v < R) (hi : Function.Injective key) (v : V)
    (hv : v ∉ vs) (h : Painted second (write second M R (key v) f) N R f key vs) :
    Painted second M N R f key (v::vs) := by
  constructor
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · have hb := hk z
      have keep (j : ℕ) (t : touches second R (key z) j) :
          N j = write second M R (key z) f j := by
        apply h.elsewhere
        intro u hu
        have hu' : key u ≠ key z := fun eq => hv ((hi eq) ▸ hu)
        have := hk u
        cases second <;> simp only [touches,if_true,Bool.false_eq_true,if_false] at * <;> omega
      cases second with
      | false => simpa [values,write] using keep (key z) rfl
      | true =>
        have ha : key z+R ≠ key z+2*R := by omega
        simp [values,keep _ (show touches true R (key z) (key z+R) from .inl rfl),
          keep _ (show touches true R (key z) (key z+2*R) from .inr rfl),write,Function.update_of_ne ha]
    · exact h.here _ hz
  · intro z hz
    rw [h.elsewhere _ (fun u hu => hz u (List.mem_cons_of_mem _ hu))]
    have ha := hz v (by simp)
    cases second with
    | false => exact Function.update_of_ne ha ..
    | true =>
      simp only [touches,if_true,not_or] at ha
      simp [write,ha.1,ha.2]

private theorem Painted.frame (h : Painted second M N R f key vs) (hk : ∀ v, key v < R)
    (z : ℕ) (hz : 3*R ≤ z) : N z = M z := by
  apply h.elsewhere
  intro v _
  have := hk v
  cases second <;> simp only [touches,if_true,Bool.false_eq_true,if_false] <;> omega

private theorem scan (second : Bool) (vs : List V) (hd : vs.Nodup)
    (hk : ∀ v, key v < R) (hi : Function.Injective key) (hR : 8*R ≤ i)
    (he : i+2*vs.length = e) (hw : Fits w e)
    (hM : Block.HoldsList i (Induce.words key (Induce.diag vs)) M) :
    ∃ N g h, Painted second M N R f key vs ∧
      Run w (atPC second) ⟨M,i,e,R,k,f,p,a,b,0⟩ (atPC second)
        ⟨N,e,e,R,k,f,p,g,h,0⟩ (stride second * vs.length) := by
  induction vs generalizing M i a b with
  | nil =>
    have he' : i = e := by simpa using he
    subst i
    exact ⟨M,a,b,⟨by simp,fun _ _ => rfl⟩,.refl _⟩
  | cons v vs ih =>
    rw [List.length_cons,Nat.mul_succ] at he
    obtain ⟨hv,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨hu,_,tail⟩ :=
      (Block.holdsList_cons_iff.mp hM).imp_right Block.holdsList_cons_iff.mp
    obtain ⟨t,hstep⟩ := record (k := k) (p := p) (f := f) (a := a) (b := b)
      second (hk v) hR (by omega) hw hu
    have away (z : ℕ) (hz : i+2 ≤ z) :
        write second M R (key v) f z = M z := by
      have := hk v
      unfold write
      split <;> repeat rw [Function.update_of_ne (by omega)]
    obtain ⟨N,g,h,hN,go⟩ := ih (i := i+2) (a := key v) (b := t) hd (by omega)
      (by omega) (tail.frame fun z hz _ => away z hz)
    refine ⟨N,g,h,hN.cons hk hi v hv,?_⟩
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact hstep.trans go

private theorem zero_marks (hd : d.Valid) (hk : ∀ v, key v < R)
    (h : Painted false M N R 0 key d.vs) : Marks N key Indexed.zero 0 (8*R) :=
  ⟨fun v => by have := hk v; omega,fun v => h.here v (hd.verts.all v)⟩

private theorem keep_zero (hk : ∀ v, key v < R) (h : Painted true M N R f key vs)
    (hz : Marks M key Indexed.zero 0 (8*R)) : Marks N key Indexed.zero 0 (8*R) := by
  refine ⟨hz.below,fun v => ?_⟩
  rw [← hz.read v]
  apply h.elsewhere
  intro u _
  have := hk v
  simp only [touches,if_true]
  omega


private theorem second_pass (hi : Function.Injective key) (hk : ∀ v, key v < R)
    (hd : d.Valid) (he : 8*R+2*d.vs.length = e) (hw : Fits w e)
    (hM : Block.HoldsList (8*R) (Induce.pack key d) M) (ok : f = 0 ∨ k ≠ 0) :
    ∃ N g h, Painted true M N R f key d.vs ∧
      Run w 5 ⟨M,e,e,R,k,f,p,a,b,0⟩ 16 ⟨N,e,e,R,k,f,p,g,h,0⟩
        (8*d.vs.length + (if f = 0 then 3 else 4)) := by
  obtain ⟨N,g,h,hN,go⟩ := scan (k := k) (f := f) (p := p) (a := a) (b := b)
    true d.vs hd.verts.nodup hk hi le_rfl he hw (Block.holdsList_append_iff.mp hM).1
  have endscan : Run w 8 ⟨N,e,e,R,k,f,p,g,h,0⟩ 16 ⟨N,e,e,R,k,f,p,g,h,0⟩ 1 :=
    yes (.eq 3 4) 16 rfl rfl (.refl _)
  refine ⟨N,g,h,hN,?_⟩
  by_cases hf : f = 0
  · rw [if_pos hf]
    refine yes (.eq 8 0) 7 rfl hf ?_
    refine rewind rfl ?_
    exact go.trans endscan
  · rw [if_neg hf]
    refine no (.eq 8 0) 7 rfl hf ?_
    refine no (.eq 7 0) 23 rfl (ok.resolve_left hf) ?_
    refine rewind rfl ?_
    exact go.trans endscan

def patch (N : Mem) (R u : ℕ) := update (update N (u+R) 0) (u+2*R) 1

private theorem patch_run (hu : u < R) (hw : Fits w (8*R)) (h : Fits w (k+1)) :
    Run w 16 ⟨M,e,e,R,k,1,u,a,b,0⟩ 22 ⟨patch M R u,e,e,R,k,1,u,a,u+2*R,k+1⟩ 6 := by
  refine no (.eq 8 0) 24 rfl (by decide : (1:ℕ) ≠ 0) ?_
  refine add 11 9 6 (u+R) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine save 11 0 (u+R) 0 rfl rfl rfl ?_
  refine add 11 11 6 (u+2*R) rfl (by decide) (show u+R+R = u+2*R by omega)
    (hw.of_le (by omega)) ?_
  refine save 11 1 (u+2*R) 1 rfl rfl rfl ?_
  refine add 12 7 1 (k+1) rfl (by decide) rfl h ?_
  exact .refl _

private theorem patch_parent [DecidableEq V] (v : V) (hi : Function.Injective key)
    (hk : ∀ v, key v < R) (hd : d.Valid) (hz : Marks M key Indexed.zero 0 (8*R))
    (hM : Block.HoldsList (8*R) (Induce.pack key d) M)
    (hn : Painted true M N R 1 key d.vs) :
    Store.Parent (patch N R (key v)) R key d (masks k v) := by
  have hv := hk v
  refine ⟨⟨hz.below,?_⟩,⟨fun u => by have := hk u; omega,?_⟩,
    ⟨fun u => by have := hk u; omega,?_⟩,?_⟩
  · intro u
    have := hk u
    rw [patch,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact (keep_zero hk hn hz).read u
  · intro u
    have := hk u
    rw [patch,Function.update_of_ne (by omega)]
    by_cases hu : u = v
    · subst u
      simp [masks,Indexed.diff,Indexed.one,Indexed.single]
    · rw [Function.update_of_ne (by exact fun e => hu (hi (Nat.add_right_cancel e)))]
      have h : N (key u+R) = 1 := (hn.here u (hd.verts.all u)).1
      simp [h,masks,Indexed.diff,Indexed.one,Indexed.single,hu]
  · intro u
    have := hk u
    by_cases hu : u = v
    · subst u
      simp [patch,masks,Indexed.single]
    · rw [patch,Function.update_of_ne (by exact fun e => hu (hi (Nat.add_right_cancel e))),
        Function.update_of_ne (by omega)]
      have h : N (key u+2*R) = 0 := (hn.here u (hd.verts.all u)).2
      simp [h,masks,Indexed.single,hu]
  · apply hM.frame
    intro z lo _
    rw [patch,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact hn.frame hk z (by omega)


/-- The result at an exit is a complete zero plan for a DAG, failure
for an exhausted budget, or the two masks and count needed by rounds. -/
theorem finish [DecidableEq V] (hi : Function.Injective key) (hk : ∀ v, key v < R)
    (hd : d.Valid) (he : 8*R+2*d.vs.length = e) (hw : Fits w e) (hb : Fits w (k+1))
    (hM : Block.HoldsList (8*R) (Induce.pack key d) M)
    (hz : Marks M key Indexed.zero 0 (8*R)) (o : Option V) :
    ∃ y pc t, Run w 5 (reply ⟨M,e,e,R,k,0,0,a,b,0⟩ key o) pc y t ∧
      step w program ⟨pc,y.data⟩ = .halt (status k o) ∧
      (5*d.vs.length+1)+t+1 = ram d.vs.length k o ∧
      Ready y.mem R key d k o ∧ ∀ z, 3*R ≤ z → y.mem z = M z := by
  cases o with
  | none =>
    obtain ⟨N,g,h,hn,go⟩ := second_pass (k := k) (a := a) (b := b) (p := 0)
      (f := 0) hi hk hd he hw hM (.inl rfl)
    let y : Bank := ⟨N,e,e,R,k,0,0,g,h,0⟩
    have ex : Run w 16 y 24 y 1 := yes (.eq 8 0) 24 rfl rfl (.refl _)
    refine ⟨y,24,_,go.trans ex,step_halt (s := ⟨24,y.data⟩) (i := 1) rfl,?_,
      ⟨keep_zero hk hn hz,⟨fun v => by have := hk v; omega,?_⟩,
        ⟨fun v => by have := hk v; omega,?_⟩,?_⟩,hn.frame hk⟩
    · simp [ram]; omega
    · exact fun v => (hn.here v (hd.verts.all v)).1
    · exact fun v => (hn.here v (hd.verts.all v)).2
    · exact hM.frame (fun z lo _ => hn.frame hk z (by omega))
  | some v =>
    by_cases h0 : k = 0
    · subst k
      let y : Bank := ⟨M,e,e,R,0,1,key v,a,b,0⟩
      refine ⟨y,23,2,?_,step_halt (s := ⟨23,y.data⟩) (i := 0) rfl,?_,hz,fun _ _ => rfl⟩
      · refine no (.eq 8 0) 7 rfl (by decide : (1:ℕ) ≠ 0) ?_
        exact yes (.eq 7 0) 23 rfl rfl (.refl _)
      · simp [ram]
    obtain ⟨N,g,h,hn,go⟩ := second_pass (k := k) (a := a) (b := b)
      (p := key v) (f := 1) hi hk hd he hw hM (.inr h0)
    have ha := patch_run (M := N) (e := e) (a := g) (b := h) (hk v)
      (hw.of_le (by omega)) hb
    let y : Bank := ⟨patch N R (key v),e,e,R,k,1,key v,g,key v+2*R,k+1⟩
    refine ⟨y,22,_,go.trans ha,?_,?_,?_,?_⟩
    · rw [status,if_neg h0]
      exact step_halt (s := ⟨22,y.data⟩) (i := 12) rfl
    · simp [ram,h0]; omega
    · rw [Ready,if_neg h0]
      exact patch_parent v hi hk hd hz hM hn
    · intro z lo
      have := hk v
      change patch N R (key v) z = _
      rw [patch,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact hn.frame hk z lo

variable [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem prefixRun (hd : d.Valid) (hi : Function.Injective key) (hk : ∀ v, key v < R)
    (hq : d.vol ≤ q) (hr : R ≤ q) (hb : k ≤ q)
    (hM : Block.HoldsList (8*R) (Induce.pack key d) M) (hw : Store.width q ≤ w) :
    let e := 8*R+2*d.vs.length
    ∃ T a b, Run w 0 (entry M d R k) 5 ⟨T,e,e,R,k,0,0,a,b,0⟩ (5*d.vs.length+1) ∧
      Marks T key Indexed.zero 0 (8*R) ∧ Block.HoldsList (8*R) (Induce.pack key d) T ∧
      (∀ u, 3*R ≤ u → T u = M u) ∧ Fits w e ∧ Fits w (k+1) := by
  let e := 8*R+2*d.vs.length
  have he : Fits w e := by
    apply ((Store.capacity hq hr key).mono hw).of_le
    rw [Induce.length_pack]
    unfold e
    omega
  have h₁ : Fits w (k+1) := by
    apply Fits.mono _ hw
    unfold Indexed.Data.vol at hq
    have ht : q < 2^(q.log2+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    rw [Fits,Store.width,show q.log2+5 = q.log2+1+4 by omega,pow_add]
    omega
  obtain ⟨T,a,b,ht,go⟩ := scan (k := k) (a := 0) (b := 0) (p := 0) (f := 0)
    false d.vs hd.verts.nodup hk hi le_rfl rfl he (Block.holdsList_append_iff.mp hM).1
  let z : Bank := ⟨T,e,e,R,k,0,0,a,b,0⟩
  have exit : Run w 0 z 5 z 1 := yes (.eq 3 4) 5 rfl rfl (.refl _)
  have zero := zero_marks hd hk ht
  have graph := hM.frame (mem' := T) (fun u h _ => ht.frame hk u (by omega))
  exact ⟨T,a,b,go.trans exit,zero,graph,ht.frame hk,he,h₁⟩

theorem setup_at (hd : d.Valid) (hi : Function.Injective key) (hk : ∀ v, key v < R)
    (hq : d.vol ≤ q) (hr : R ≤ q) (hb : k ≤ q)
    (hM : Block.HoldsList (8*R) (Induce.pack key d) M) (hw : Store.width q ≤ w) :
    ∃ N, Produces w M N key d R k := by
  let e := 8*R+2*d.vs.length
  obtain ⟨T,a,b,go,zero,graph,ht,he,h₁⟩ := prefixRun hd hi hk hq hr hb hM hw
  let z : Bank := ⟨T,e,e,R,k,0,0,a,b,0⟩
  obtain ⟨y,pc,t,hgo,halt,eq,ready,away⟩ := finish (a := a) (b := b)
    hi hk hd rfl he h₁ graph zero (d.pivot Indexed.zero).val
  have frame (u : ℕ) (hu : 3*R ≤ u) : y.mem u = M u := (away u hu).trans (ht u hu)
  exact ⟨y.mem,⟨z,y,pc,t,go,zero,graph,hgo,halt,rfl,eq⟩,
    ready,frame,hM.frame (fun u lo _ => frame u (by omega))⟩

theorem setup (hd : d.Valid) (hi : Function.Injective key) (hk : ∀ v, key v < R)
    (hq : d.vol ≤ q) (hr : R ≤ q) (hb : k ≤ q)
    (hM : Block.HoldsList (8*R) (Induce.pack key d) M) :
    ∃ N, Produces (Store.width q) M N key d R k :=
  setup_at hd hi hk hq hr hb hM le_rfl


omit [Fintype V] [DecidableEq V] in
theorem entry_bounded (M : Mem) (d : Indexed.Data V) (hM : ∀ z, Fits w (M z))
    (hq : d.vol ≤ q) (hr : R ≤ q) (hb : k ≤ q) (hw : Store.width q ≤ w) :
    (entry M d R k).data.Bounded w := by
  have hx : Fits w (16*q+2) := by
    apply Fits.mono _ hw
    unfold Indexed.Data.vol at hq
    have ht : q < 2^(q.log2+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    rw [Fits,Store.width,show q.log2+5 = q.log2+1+4 by omega,pow_add]
    omega
  have hr' : Fits w R := hx.of_le (by omega)
  have hb' : Fits w k := hx.of_le (by omega)
  have he : Fits w (8*R+2*d.vs.length) := hx.of_le (by unfold Indexed.Data.vol at hq; omega)
  have hi : Fits w (8*R) := hx.of_le (by omega)
  have h₂ : Fits w 2 := hx.of_le (by omega)
  have h₁ : Fits w 1 := hx.of_le (by omega)
  refine ⟨?_,hM⟩
  intro i
  fin_cases i <;> first | exact fits_zero w | exact h₁ | exact h₂ | exact hr' | exact hb' | exact he | exact hi

omit [Fintype V] [DecidableEq V] in
theorem reply_bounded (z : Bank) (o : Option V) (h : z.data.Bounded w)
    (hk : ∀ v, key v < R) (hr : Fits w R) : (reply z key o).data.Bounded w := by
  have hf : Fits w o.isSome.toNat := by
    cases o
    · exact fits_zero w
    · exact h.1 1
  have hp : Fits w ((o.map key).getD 0) := by
    cases o with
    | none => exact fits_zero w
    | some v => exact hr.of_le (hk v).le
  have ha := Data.Bounded.set (i := 8) h hf
  rw [Bank.set _ _ _ (by decide)] at ha
  have hb := Data.Bounded.set (i := 9) ha hp
  rw [Bank.set _ _ _ (by decide)] at hb
  exact hb

theorem Produces.bounded (h : Produces w M N key d R k) (hk : ∀ v, key v < R)
    (hq : d.vol ≤ q) (hr : R ≤ q) (hb : k ≤ q) (hw : Store.width q ≤ w)
    (hM : ∀ z, Fits w (M z)) : ∀ z, Fits w (N z) := by
  obtain ⟨z,y,pc,t,go,_,_,next,_,rfl,_⟩ := h.path
  have h₀ := entry_bounded M d hM hq hr hb hw
  have h₁ : z.data.Bounded w := go.bounded h₀
  exact (next.bounded (reply_bounded _ _ h₁ hk (h₀.1 6))).2

end DFVS.Flat.SplitStart
