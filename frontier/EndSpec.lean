import RecAttach

/-! # Reading the first halt on the original arc list

The physical input includes the clamped budget, the arc count before
deduplication, and all pairs in list order.  The output bank is defined
using the same count.  The solver's logical minimum property alone only
distinguishes one from all other words.  For the binary representation we
also recover the root return at the unique halting state.
-/
namespace DFVS.Flat.EndSpec
open Cslib.WordRAM Finset
open Induce (Mem)

variable {n k w t u c : ℕ} {es : List (Fin n × Fin n)} {P : Program .standard 345}
  {z : Data 345} {worker : Link.Segment 345}

def input (es : List (Fin n × Fin n)) (k : ℕ) :=
  n :: es.length :: min k n :: es.flatMap (fun e => [e.1.val,e.2.val])

theorem input_eq (es : List (Fin n × Fin n)) (k : ℕ) :
    Dedup.input es k = input es k := by
  have eq : InitControl.endpoints es = es.flatMap (fun e => [e.1.val,e.2.val]) := by
    induction es with
    | nil => rfl
    | cons e es ih => rw [InitControl.endpoints,ih];rfl
  exact congrArg (fun l => n :: es.length :: min k n :: l) eq

def marked (n m : ℕ) (M : Mem) : Finset (Fin n) :=
  univ.filter fun v => M (7*(n+m+1)+v.val) = 1

theorem output (n m : ℕ) (M : Mem) (flag : ℕ) :
    (Slots.answer n m M flag).map Indexed.read =
      if flag = 1 then some (marked n m M) else none := by
  unfold Slots.answer
  split
  · simp only [Option.map_some]
    apply congrArg some
    ext v
    simp [marked,add_comm v.val]
  rfl

theorem minimum_iff (es : List (Fin n × Fin n)) (k : ℕ) (M : Mem) (flag time : ℕ) :
    let X := marked n es.length M
    let G := fun a b => (a,b) ∈ es
    Compression.Minimum (Indexed.relation n es) k
      ⟨(Slots.answer n es.length M flag).map Indexed.read,time⟩ ↔
      (flag = 1 ↔ ∃ Y : Finset (Fin n), Y.card ≤ k ∧ FVS G Y) ∧
      (flag ≠ 1 ↔ ∀ Y : Finset (Fin n), FVS G Y → k < Y.card) ∧
      (flag = 1 → X.card ≤ k ∧ FVS G X ∧ ∀ Y, FVS G Y → X.card ≤ Y.card) := by
  intro X G
  rw [output]
  by_cases e : flag = 1
  · rw [if_pos e]
    constructor
    · rintro ⟨⟨yes,_⟩,opt⟩
      have ⟨le,hx⟩ := yes X rfl
      exact ⟨⟨fun _ => ⟨X,le,hx⟩,fun _ => e⟩,
        ⟨fun no => (no e).elim,fun big _ => (big X hx).not_ge le⟩,
        fun _ => ⟨le,hx,opt X rfl⟩⟩
    rintro ⟨_,_,ok⟩
    obtain ⟨le,hx,small⟩ := ok e
    exact ⟨⟨fun Y he => by cases he;exact ⟨le,hx⟩,by intro h;cases h⟩,
      fun Y he => by cases he;exact small⟩
  rw [if_neg e]
  constructor
  · rintro ⟨⟨_,no⟩,_⟩
    exact ⟨⟨fun yes => (e yes).elim,fun ⟨Y,le,hy⟩ => (no rfl Y le hy).elim⟩,
      ⟨fun _ Y hy => lt_of_not_ge fun le => no rfl Y le hy,fun _ => e⟩,fun yes => (e yes).elim⟩
  rintro ⟨_,no,_⟩
  exact ⟨⟨(by intro Y h;cases h),fun _ Y le hy => (no.mp e Y hy).not_ge le⟩,by intro Y h;cases h⟩

/-- The solver interface before eliminating the abstract answer type. -/
def Raw (P : Program .standard 345) (es : List (Fin n × Fin n)) (k w t : ℕ) : Prop :=
  ∃ z u, Runs w P (State.init (Dedup.input es k)) ⟨8910,z⟩ u ∧
    run w P t (State.init (Dedup.input es k)) = some (z.regs (RecRAM.upper 41),u+1) ∧
    z.Bounded w ∧
    Compression.Minimum (Indexed.relation n es) k
      ⟨(Slots.answer n es.length z.mem (z.regs (RecRAM.upper 41))).map Indexed.read,u+1⟩ ∧ u+1 ≤ t

theorem same {s x y : State 345} (r : Runs w P s x u) (q : Runs w P s y u) : x = y := by
  induction r generalizing y with
  | refl => exact q.zero
  | tail _ _ _ _ step ih =>
    obtain ⟨a,h,g⟩ := q.succ
    cases ih h
    unfold Next at step g
    exact Outcome.next.inj (step.symm.trans g)

theorem stopped {s x : State 345} {v : ℕ} (r : Runs w P s x u)
    (h : run w P t s = some (v,u+1)) : step w P x = .halt v := by
  obtain ⟨y,m,g,e,le⟩ := Executes.of_run h
  cases Nat.succ.inj le
  rw [same r g,e]

theorem pending {s x : State 345} (r : Runs w P s x u) (le : t ≤ u) :
    run w P t s = none := by
  induction r using Relation.RelatesInSteps.head_induction_on generalizing t with
  | hrefl => rw [Nat.eq_zero_of_le_zero le,run]
  | hhead h _ ih =>
    cases t with
    | zero => rfl
    | succ t =>
      unfold Next at h
      simp only [run,h,ih (Nat.le_of_succ_le_succ le),Option.map_none]

def Result (P : Program .standard 345) (es : List (Fin n × Fin n)) (k w t : ℕ) : Prop :=
  let s : State 345 := State.init (input es k)
  let G := fun a b => (a,b) ∈ es
  ∃ (z : Data 345) (u : ℕ), let X := marked n es.length z.mem
    Runs w P s ⟨8910,z⟩ u ∧ step w P ⟨8910,z⟩ = .halt (z.regs 337) ∧
    run w P t s = some (z.regs 337,u+1) ∧ (∀ r ≤ u, run w P r s = none) ∧
    z.Bounded w ∧ u+1 ≤ t ∧
    (z.regs 337 = 1 ↔ ∃ Y : Finset (Fin n), Y.card ≤ k ∧ FVS G Y) ∧
    (z.regs 337 ≠ 1 ↔ ∀ Y : Finset (Fin n), FVS G Y → k < Y.card) ∧
    (z.regs 337 = 1 → X.card ≤ k ∧ FVS G X ∧ ∀ Y, FVS G Y → X.card ≤ Y.card)

theorem readout (h : Raw P es k w t) : Result P es k w t := by
  obtain ⟨z,u,r,go,bd,ans,le⟩ := h
  rw [input_eq] at r go
  exact ⟨z,u,r,stopped r go,go,fun _ ht => pending r ht,bd,le,(minimum_iff _ _ _ _ _).mp ans⟩

open RecRAM (bits packed upper)

def Binary (n m : ℕ) (z : Data 345) : Prop :=
  (z.regs 337 = 0 ∨ z.regs 337 = 1) ∧
  (z.regs 337 = 1 → ∀ v : Fin n,
    z.mem (7*(n+m+1)+v.val) = 0 ∨ z.mem (7*(n+m+1)+v.val) = 1)

theorem returned {m b i j : ℕ} {x : Data 48} {B D : Mem}
    {ans : Indexed.RecControl.Answer (Fin n)}
    (im : RecRAM.Image (n+m+1) b x B D z)
    (r : RecRAM.Returned (n+m+1) i j Fin.val ans x) :
    Binary n m z := by
  have he : z.regs 337 = ans.isSome.toNat := (im.regs 41).trans r.flag
  unfold Binary
  rw [he]
  cases ans with
  | none => simp
  | some X =>
    refine ⟨.inr rfl,fun _ v => ?_⟩
    rw [add_comm _ v.val,im.mem,RecRAM.low ((Dedup.room n m).of_le (by omega)),
      r.result X rfl v]
    cases X v <;> simp

set_option maxRecDepth 30000 in
theorem binary (cb : RecRAM.Callback worker (n+es.length+1) (min k n) c)
    (r : Runs (bits (n+es.length+1) (min k n)) (packed worker)
      (State.init (input es k)) ⟨8910,z⟩ u)
    (stop : step (bits (n+es.length+1) (min k n)) (packed worker) ⟨8910,z⟩ =
      .halt (z.regs 337)) : Binary n es.length z := by
  obtain ⟨xs,hx,x,y,B,D,t,front,_,len,_,s,clean,im,bound⟩ := RecRAM.start worker es k
  obtain ⟨a,l,run,_,done⟩ := RecRAM.root_search hx len s
  have site := RecRAM.packed_sites worker
  obtain ⟨last,_,_,v,go,_,out,_,_⟩ :=
    RecRAM.substitute site (cb.implements _) (by omega) run im clean bound
  rw [input_eq] at front
  have all : Runs (bits (n+es.length+1) (min k n)) (packed worker)
      (State.init (input es k)) ⟨8910,last⟩ (t+v) := front.trans go
  have endLast : step (bits (n+es.length+1) (min k n)) (packed worker) ⟨8910,last⟩ =
      .halt (last.regs 337) := step_halt (i := upper 41) site.last
  have eq := (Executes.of_runs r (Executes.halt stop)).unique
    (Executes.of_runs all (Executes.halt endLast))
  have e : z = last := congrArg State.data (same r (Nat.succ.inj eq.2 ▸ all))
  rw [e]
  exact returned out done

/-- Direct partial-budget optimum on the caller's original vertex set.
The mask bank has specified contents only on success. -/
def Exact (P : Program .standard 345) (es : List (Fin n × Fin n)) (k w t : ℕ) : Prop :=
  let q := n+es.length+1
  let s : State 345 := State.init (input es k)
  let G := fun a b => (a,b) ∈ es
  InputFits w (input es k) ∧ Fits w (7*q+n) ∧
  ∃ (z : Data 345) (u : ℕ),
    let X := (univ : Finset (Fin n)).filter fun v => z.mem (7*q+v.val) = 1
    Runs w P s ⟨8910,z⟩ u ∧ step w P ⟨8910,z⟩ = .halt (z.regs 337) ∧
    run w P t s = some (z.regs 337,u+1) ∧ (∀ r ≤ u, run w P r s = none) ∧
    z.Bounded w ∧ u+1 ≤ t ∧
    (z.regs 337 = 0 ∨ z.regs 337 = 1) ∧
    (z.regs 337 = 0 ↔ ∀ Y : Finset (Fin n), FVS G Y → k < Y.card) ∧
    (z.regs 337 = 1 ↔ ∃ Y : Finset (Fin n), Y.card ≤ k ∧ FVS G Y) ∧
    (z.regs 337 = 1 →
      (∀ v : Fin n, z.mem (7*q+v.val) = 0 ∨ z.mem (7*q+v.val) = 1) ∧
      X.card ≤ k ∧ FVS G X ∧ ∀ Y, FVS G Y → X.card ≤ Y.card)

theorem exact_bits (cb : RecRAM.Callback worker (n+es.length+1) (min k n) c)
    (h : Raw (packed worker) es k (bits (n+es.length+1) (min k n)) t) :
    Exact (packed worker) es k (bits (n+es.length+1) (min k n)) t := by
  obtain ⟨z,u,r,stop,go,first,bd,le,yes,no,ans⟩ := readout h
  have ⟨flag,mask⟩ := binary cb r stop
  have hw : Slots.width (n+es.length+1) ≤ bits (n+es.length+1) (min k n) :=
    (Nat.le_add_right _ 2).trans (RecRAM.bits_le _ _)
  refine ⟨?_,?_,z,u,r,stop,go,first,bd,le,flag,?_,yes,fun ok => ⟨mask ok,ans ok⟩⟩
  · rw [← input_eq]
    exact (Dedup.input_fits es k).mono hw
  · exact ((Dedup.room n es.length).of_le (by omega)).mono hw
  rw [← no]
  omega

end DFVS.Flat.EndSpec
