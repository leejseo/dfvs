import Restoration
import Ascent

/-!
# A retry controller for restoration budgets

The controller invokes a traversal of the same saved frames at each
budget. The return bit from that traversal is the only branch input
besides the two budget registers. Every retry starts in the memory
left by the preceding traversal.
-/
namespace DFVS.Flat.Budgets
open Cslib.WordRAM
open Induce (Mem Marks)
open Indexed (Mask Code oracleFree)
open Slots (width Words Reply GraphAt Keep)
open Restoration (Frames Attempts trials unwind)

/-- Registers 0 and 1 are constants, 2 is the current budget, 3 is the
inclusive upper bound, and 4 receives the success bit at the port. -/
def program : Program .standard 5 := [
  .branch (.eq 4 1) 4, .branch (.eq 2 3) 5,
  .op (.bin .add 2 2 1), .jump 0, .halt 1, .halt 0]

theorem fixed : program.length = 6 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def regs (M : Mem) (k j bit : ℕ) : Data 5 := ⟨![0,1,j,k,bit],M⟩

def port (M : Mem) (k j bit : ℕ) : State 5 := ⟨0,regs M k j bit⟩

def entry (M : Mem) (k : ℕ) := port M k 0 0

variable {V : Type} {M N T : Mem} {key : V → ℕ} {F : Frames V}
  {w q k j t l : ℕ} {d : Indexed.Data V} {W : Mask V} {L : List V}

theorem retry (M : Mem) (hj : j < k) (hk : Fits w k) :
    Runs w program (port M k j 0) (port M k (j+1) 0) 4 := by
  refine Relation.RelatesInSteps.head _ ⟨1,regs M k j 0⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 4 1) (t := 4) rfl,if_neg (by change ¬(0:ℕ) = 1; decide)]
    rfl
  refine Relation.RelatesInSteps.head _ ⟨2,regs M k j 0⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 2 3) (t := 5) rfl,
      if_neg (show ¬(Cond.eq 2 3).Holds (regs M k j 0) from hj.ne)]
  refine Relation.RelatesInSteps.head _ ⟨3,regs M k (j+1) 0⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨2,regs M k j 0⟩) (o := .bin .add 2 2 1) rfl ?_
    change (regs M k j 0).put w 2 (j+1) = _
    rw [Data.put_of_fits (hk.of_le hj)]
    apply congrArg some
    apply Data.ext
    · funext r; fin_cases r <;> rfl
    rfl
  exact .single (step_jump (s := ⟨3,regs M k (j+1) 0⟩) (t := 0) rfl)

theorem success (M : Mem) (k j : ℕ) : Executes w program (port M k j 1) 1 2 := by
  refine Executes.head (t := ⟨4,regs M k j 1⟩) ?_
    (Executes.halt (step_halt (s := ⟨4,regs M k j 1⟩) (i := 1) rfl))
  unfold Next
  rw [step_branch (c := .eq 4 1) (t := 4) rfl,if_pos (by rfl)]
  rfl

theorem exhausted (M : Mem) (k : ℕ) : Executes w program (port M k k 0) 0 3 := by
  refine Executes.head (t := ⟨1,regs M k k 0⟩) ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 4 1) (t := 4) rfl,if_neg (by change ¬(0:ℕ) = 1; decide)]
    rfl
  refine Executes.head (t := ⟨5,regs M k k 0⟩) ?_
    (Executes.halt (step_halt (s := ⟨5,regs M k k 0⟩) (i := 0) rfl))
  unfold Next
  rw [step_branch (c := .eq 2 3) (t := 5) rfl,if_pos (by rfl)]

theorem fits (hk : k ≤ q) : Fits (width q) k := by
  by_cases hz : q = 0
  · rw [show k = 0 by omega]
    exact fits_zero _
  exact (Slots.room (q := q) (i := 0) (by omega) (by omega)).of_le
    (by unfold Slots.stride; omega)

theorem bounded {s : State 5} {bit : ℕ} (hm : Words (width q) M)
    (hk : k ≤ q) (hj : j ≤ k) (hb : bit ≤ 1)
    (go : Runs (width q) program (port M k j bit) s l) : s.data.Bounded (width q) := by
  have ho : Fits (width q) 1 := by
    unfold Fits width
    exact Nat.one_lt_two_pow (by omega)
  apply go.bounded
  refine ⟨?_,hm⟩
  intro r
  fin_cases r
  · exact fits_zero _
  · exact ho
  · exact fits (hj.trans hk)
  · exact fits hk
  exact ho.of_le hb

variable [DecidableEq V] [Fintype V]

/-- A budget contributes a charge only when an ascent actually starts.
This includes the ascent controller and four retry instructions. -/
def allowance (F : Frames V) : ℕ → ℕ
  | 0 => 4*F.length+6
  | j+1 =>
    match (trials F j).1 with
    | none => allowance F j + (4*F.length+6)
    | some _ => allowance F j

def answer (F : Frames V) (j : ℕ) := (unwind j F).1.isSome.toNat

/-- The list index records calls in execution order. The two natural
number indices count retry instructions and the ascent charges from
the original Attempts derivation, respectively. -/
inductive Path (q : ℕ) (key : V → ℕ) (F : Frames V) (k : ℕ) :
    State 5 → State 5 → List ℕ → ℕ → ℕ → Prop where
  | call {M N : Mem} {j t : ℕ} (hj : j ≤ k)
      (go : Restoration.Ascent q key j 0 F M N t) :
      Path q key F k (port M k j 0) (port N k j (answer F j)) [j] 0 t
  | again {M : Mem} {j : ℕ} (hj : j < k)
      (go : Runs (width q) program (port M k j 0) (port M k (j+1) 0) 4) :
      Path q key F k (port M k j 0) (port M k (j+1) 0) [] 4 0
  | seq {a b c : State 5} {L R : List ℕ} {i j s t : ℕ}
      (left : Path q key F k a b L i s) (right : Path q key F k b c R j t) :
      Path q key F k a c (L++R) (i+j) (s+t)

/-- Keep the upper limit fixed while proving a prefix of its retries.
A successful prefix has no further port calls. -/
theorem prefixRun (go : Attempts q key F j M N t) (hj : j ≤ k) (hk : k ≤ q) :
    ∃ u a, u ≤ j ∧ a ≤ t ∧
      Path q key F k (entry M k) (port N k u (answer F u)) (List.range (u+1)) (4*u) a ∧
      (unwind u F).1 = (trials F j).1 ∧
      (∀ i < u, (unwind i F).1 = none) ∧
      ((trials F j).1 = none → u = j) ∧
      allowance F j = (u+1)*(4*F.length+6) := by
  induction go with
  | first as =>
    exact ⟨0,_,le_rfl,le_rfl,.call hj as,rfl,by simp,fun _ => rfl,by simp [allowance]⟩
  | @more j t c M T N past fail as ih =>
    obtain ⟨u,a,hu,ha,run,eq,first,last,hcost⟩ := ih (by omega)
    have := last fail
    subst u
    have no : (unwind j F).1 = none := eq.trans fail
    rw [show answer F j = 0 by simp [answer,no]] at run
    have new := (run.seq (.again hj (retry T hj (fits hk)))).seq (.call hj as)
    refine ⟨j+1,a+c,le_rfl,by omega,?_,?_,?_,fun _ => rfl,?_⟩
    · simpa only [List.append_nil,Nat.add_zero,← List.range_succ,Nat.mul_succ] using new
    · simp [trials,fail]
    · intro i hi
      by_cases h : i = j
      · exact h.symm ▸ no
      exact first _ (by omega)
    simp only [allowance,fail,hcost,Nat.succ_mul]
  | @stop j t M N X past ok ih =>
    obtain ⟨u,a,hu,ha,run,eq,first,_,hcost⟩ := ih (by omega)
    refine ⟨u,a,by omega,by omega,run,?_,first,?_,?_⟩
    · simp [trials,ok,eq]
    · simp [trials,ok]
    simp [allowance,ok,hcost]

/-- A controller invokes budgets exactly 0 through j. The last port's
reply is followed by the actual halting instructions at the same memory.
The first inequality accounts for retries alone. The second also pays
for the controller within each ascent. -/
structure Complete (q : ℕ) (key : V → ℕ) (F : Frames V) (k : ℕ) (M N : Mem) (t : ℕ) :
    Prop where
  trace : ∃ j a c, j ≤ k ∧ a ≤ t ∧
    Path q key F k (entry M k) (port N k j (answer F j)) (List.range (j+1)) (4*j) a ∧
    (∀ i < j, (unwind i F).1 = none) ∧ (unwind j F).1 = (trials F k).1 ∧
    ((trials F k).1 = none → j = k) ∧
    Executes (width q) program (port N k j (answer F j)) (trials F k).1.isSome.toNat c ∧
    a+4*j+c ≤ t+4*(k+1) ∧
    a+(j+1)*(4*F.length+2)+4*j+c ≤ t+allowance F k

theorem control (go : Attempts q key F k M N t) (hk : k ≤ q) :
    Complete q key F k M N t := by
  obtain ⟨j,a,hj,ha,path,eq,first,last,charge⟩ := prefixRun go le_rfl hk
  have stop : ∃ c ≤ 3, Executes (width q) program (port N k j (answer F j))
      (trials F k).1.isSome.toNat c := by
    rw [answer,eq]
    cases h : (trials F k).1 with
    | none =>
      rw [last h]
      exact ⟨3,le_rfl,exhausted _ _⟩
    | some _ => exact ⟨2,by decide,success _ _ _⟩
  obtain ⟨c,hc,done⟩ := stop
  refine ⟨j,a,c,hj,ha,path,first,eq,last,done,by omega,?_⟩
  rw [charge,show 4*F.length+6 = (4*F.length+2)+4 by omega,Nat.mul_add (j+1) (4*F.length+2) 4]
  omega

/-! ### Paying for the additional control instructions -/

private theorem unwind_lower (F : Frames V) (j : ℕ) :
    2*F.length+1 ≤ (Isolate.unwind oracleFree j F).2 := by
  induction F with
  | nil => exact le_rfl
  | cons p F ih =>
    rcases p with ⟨g,v⟩
    rw [List.length_cons,Isolate.unwind]
    dsimp only
    omega

theorem ascent_le (d : Indexed.Data V) (L : List V) (j : ℕ) :
    4*(Isolate.frames d L).length+6 ≤ 6*(d.restoreList oracleFree j L).time := by
  rw [(Isolate.restore_eq d oracleFree j L).2]
  have := unwind_lower (Isolate.frames d L) j
  omega

theorem allowance_le (d : Indexed.Data V) (L : List V) (k : ℕ) :
    allowance (Isolate.frames d L) k ≤ 6*(d.tryBudgets oracleFree L k).time := by
  induction k with
  | zero => exact ascent_le d L 0
  | succ j ih =>
    rw [allowance,Indexed.Data.tryBudgets,Code.time_bind,
      ← (Restoration.trials_eq d L j).1]
    cases (trials (Isolate.frames d L) j).1 with
    | none =>
      have := ascent_le d L (j+1)
      dsimp only
      omega
    | some _ => dsimp only; omega

def charge (d : Indexed.Data V) (W : Mask V) (k : ℕ) :=
  Restoration.charge d W k + allowance (Isolate.frames d (d.list W).val) k

theorem charge_le (d : Indexed.Data V) (W : Mask V) (k : ℕ) :
    charge d W k ≤ 48*(d.restore oracleFree W k).time := by
  have hold := Restoration.charge_le d W k
  have h := allowance_le d (d.list W).val k
  rw [Indexed.Data.restore,Code.time_bind] at hold ⊢
  unfold charge
  omega

/-! ### A complete restoration with the same memory witnesses -/

structure Execution (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W : Mask V) (k : ℕ) : Prop extends Restoration.Execution q M N key d W k where
  positive : 0 < q
  size : (Isolate.frames d (d.list W).val).length ≤ q
  controller : ∀ B T a, Attempts q key (Isolate.frames d (d.list W).val) k B T a →
    Complete q key (Isolate.frames d (d.list W).val) k B T a

theorem lift (e : Restoration.Execution q M N key d W k) :
    Execution q M N key d W k := by
  have hv := e.volume
  unfold Indexed.Data.vol at hv
  refine ⟨e,by omega,?_,fun _ _ _ go => control go e.budget⟩
  rw [Isolate.frames_length,Indexed.Data.val_list]
  exact (List.length_filter_le _ _).trans (by omega)

theorem execute (hd : d.Valid) (hv : d.vol ≤ q) (hk : k ≤ q) (hn : Keys.Names key q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (hW : Marks M key W (7*q) (8*q)) :
    ∃ N, Execution q M N key d W k ∧ Words (width q) N ∧
      Keep M N (Slots.stride q) (42*(q*q)) ∧
      Reply N key (d.restore oracleFree W k).val (7*q) := by
  obtain ⟨N,e,words,keep,reply⟩ := Restoration.execute hd hv hk hn hm hg hW
  exact ⟨N,lift e,words,keep,reply⟩

open Restoration (Cleared clearProgram cleared Seed Located base Transfer bank seedTime)

theorem Execution.measured (e : Execution q M N key d W k) :
    let L := (d.list W).val
    let F := Isolate.frames d L
    let x := (d.restore oracleFree W k).val
    ∃ U A B D T t a c,
      Cleared q M U key d ∧
      run (width q) clearProgram (5*d.vs.length+2) ⟨0,cleared M q d⟩ =
        some (0,5*d.vs.length+2) ∧
      Reinsert.Extracted (width q) U A key d W (8*q) (7*q) (10*q) ∧
      run (width q) Reinsert.program (Reinsert.listTime d W)
        ⟨0,(Reinsert.listEntry U d (8*q) (7*q) (10*q)).data⟩ =
          some (10*q+L.length,Reinsert.listTime d W) ∧
      Seed q key d L A B ∧
      ((L = [] ∧ B = D) ∨
        Isolate.Descent (width q) B D key d L (10*q) (base q) (Isolate.stride q)) ∧
      run (width q) Isolate.program (Isolate.cost d L)
        ⟨0,(Isolate.entry B (10*q) L.length (base q) (Isolate.stride q)).data⟩ =
          some (base q+L.length*Isolate.stride q,t) ∧
      Located q D key 0 F ∧ Attempts q key F k D T a ∧ Complete q key F k D T a ∧
      Reply T key x (bank q F) ∧ Transfer q T N key d x (bank q F) ∧
      Slots.Moves (width q) T N c ∧
      (5*d.vs.length+2) + Reinsert.listTime d W + (seedTime d L+t) + (a+allowance F k) + c + 1 ≤
        charge d W k := by
  obtain ⟨U,A,B,D,T,t,a,c,cl,start,ex,list,seed,down,halt,loc,att,reply,give,moves,le⟩ :=
    e.toExecution.measured
  refine ⟨U,A,B,D,T,t,a,c,cl,start,ex,list,seed,down,halt,loc,att,
    e.controller D T a att,reply,give,moves,?_⟩
  unfold charge
  omega

/-! ### Replacing the ascent calls by their own controller runs -/

/-- The time index now includes every invocation of the inner controller,
as well as its charged insertion calls. -/
inductive Trace (q : ℕ) (key : V → ℕ) (F : Frames V) (k : ℕ) :
    State 5 → State 5 → List ℕ → ℕ → Prop where
  | call {M N : Mem} {j t : ℕ} (hj : j ≤ k)
      (run : Ascent.Executed q key j 0 F M N t) :
      Trace q key F k (port M k j 0) (port N k j (answer F j)) [j] (Ascent.charge F t)
  | again {M : Mem} {j : ℕ} (hj : j < k)
      (run : Runs (width q) program (port M k j 0) (port M k (j+1) 0) 4) :
      Trace q key F k (port M k j 0) (port M k (j+1) 0) [] 4
  | seq {a b c : State 5} {L R : List ℕ} {i j : ℕ}
      (left : Trace q key F k a b L i) (right : Trace q key F k b c R j) :
      Trace q key F k a c (L++R) (i+j)

omit [DecidableEq V] [Fintype V] in
theorem entry_bounded (hm : Words (width q) M) (hk : k ≤ q) :
    (entry M k).data.Bounded (width q) :=
  bounded (j := 0) (bit := 0) hm hk (Nat.zero_le _) (Nat.zero_le _) (.refl _)

theorem Trace.bounded {s u : State 5} {js : List ℕ}
    (tr : Trace q key F k s u js t) (h : s.data.Bounded (width q)) :
    u.data.Bounded (width q) := by
  induction tr with
  | @call M N j _ _ go =>
    refine ⟨?_,go.words h.2⟩
    intro r
    have hw : Fits (width q) (answer F j) := by
      apply (fits_one (w := width q) (by unfold width; omega)).of_le
      unfold answer
      cases (unwind j F).1 <;> simp
    fin_cases r
    · exact h.1 0
    · exact h.1 1
    · exact h.1 2
    · exact h.1 3
    exact hw
  | again _ go => exact go.bounded h
  | seq _ _ left right => exact right (left h)

theorem Path.expand {s u : State 5} {js : List ℕ}
    (p : Path q key F k s u js l t) (hq : 0 < q) (hf : F.length ≤ q) (hk : k ≤ q) :
    Trace q key F k s u js (t+js.length*(4*F.length+2)+l) := by
  induction p with
  | call hj a =>
    simpa only [List.length_singleton,one_mul,Nat.add_zero,Ascent.charge] using
      Trace.call hj (Ascent.execute a hq (by simpa) (hj.trans hk))
  | again hj r =>
    simp only [List.length_nil,zero_mul,Nat.zero_add]
    exact Trace.again (key := key) (F := F) hj r
  | seq _ _ ih₁ ih₂ =>
    rw [List.length_append,Nat.add_mul]
    convert ih₁.seq ih₂ using 1; omega

/-- The terminal instruction of each inner controller supplies exactly
the bit tested at position zero in the outer controller. -/
theorem Complete.expand (h : Complete q key F k M N t)
    (hq : 0 < q) (hf : F.length ≤ q) (hk : k ≤ q) :
    ∃ j a c, j ≤ k ∧
      Trace q key F k (entry M k) (port N k j (answer F j)) (List.range (j+1)) a ∧
      (∀ i < j, (unwind i F).1 = none) ∧ (unwind j F).1 = (trials F k).1 ∧
      ((trials F k).1 = none → j = k) ∧
      Executes (width q) program (port N k j (answer F j)) (trials F k).1.isSome.toNat c ∧
      a+c ≤ t+allowance F k := by
  obtain ⟨j,a,c,hj,_,run,failed,answer,none,stop,_,le⟩ := h.trace
  have h := run.expand hq hf hk
  rw [List.length_range] at h
  exact ⟨j,_,c,hj,h,failed,answer,none,stop,le⟩

theorem Execution.physical (e : Execution q M N key d W k) :
    let L := (d.list W).val
    let F := Isolate.frames d L
    let x := (d.restore oracleFree W k).val
    ∃ U A B D T t j a f c,
      Cleared q M U key d ∧
      Reinsert.Extracted (width q) U A key d W (8*q) (7*q) (10*q) ∧
      Seed q key d L A B ∧
      ((L = [] ∧ B = D) ∨
        Isolate.Descent (width q) B D key d L (10*q) (base q) (Isolate.stride q)) ∧
      run (width q) Isolate.program (Isolate.cost d L)
        ⟨0,(Isolate.entry B (10*q) L.length (base q) (Isolate.stride q)).data⟩ =
          some (base q+L.length*Isolate.stride q,t) ∧
      Located q D key 0 F ∧ j ≤ k ∧
      Trace q key F k (entry D k) (port T k j (answer F j)) (List.range (j+1)) a ∧
      (∀ i < j, (unwind i F).1 = none) ∧ (unwind j F).1 = x ∧
      (x = none → j = k) ∧
      Executes (width q) program (port T k j (answer F j)) x.isSome.toNat f ∧
      Reply T key x (bank q F) ∧ Transfer q T N key d x (bank q F) ∧
      Slots.Moves (width q) T N c ∧
      (5*d.vs.length+2) + Reinsert.listTime d W + (seedTime d L+t) + (a+f) + c + 1 ≤
        charge d W k := by
  obtain ⟨U,A,B,D,T,t,s,c,cl,_,ex,_,seed,down,halt,loc,_,budget,reply,give,moves,le⟩ :=
    e.measured
  obtain ⟨j,a,f,hj,run,fail,ans,none,stop,ht⟩ := budget.expand e.positive e.size e.budget
  have eq := Restoration.result_eq d W k
  unfold Restoration.result at eq
  rw [eq] at ans none stop
  exact ⟨U,A,B,D,T,t,j,a,f,c,cl,ex,seed,down,halt,loc,hj,run,fail,ans,none,stop,reply,
    give,moves,by omega⟩

end DFVS.Flat.Budgets
