import Rounds
import Regions

/-!
# Returning from the region port in the same memory

Lift the controller of Rounds from a fixed memory to the succession
of memories written by the region procedures. A retry carries the
remaining count, both new masks and the exact last memory. The
root-pair query retains its indexed semantics.
-/
namespace DFVS.Flat.RegionRounds
open Cslib.WordRAM
open Induce (Mem)
open Slots (GraphAt Keep Words width stride)
open Indexed (Mask Division Code)
open Rounds (Segment start bank program)

variable {V : Type} [Fintype V] [DecidableEq V]
  {q k t n c : ℕ} {key : V → ℕ} {d : Indexed.Data V} {v : V}
  {M N T : Mem} {S B R Y : Mask V} {p : Division V}


/-- Interface between the side code of the region selector and the
single presence bit tested by the controller. Register 5 takes the
selected budget, and is cleared on a retry. -/
def decoder : Program .standard 6 := [
  .branch (.eq 4 0) 3, .op (.copy 4 1), .halt 4, .op (.copy 5 0), .halt 4]

theorem fixed : decoder.length = 5 ∧ decoder.IsRandFree ∧ ¬decoder.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [decoder,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth]

def response (M : Mem) (k t : ℕ) : Option (Division V) → Data 6
  | some p => bank M k t 1 p.budget
  | none => bank M k t 0 0

def returnPC (o : Option (Division V)) := if o.isSome then 2 else 4

structure Reply (q : ℕ) (M : Mem) (k t : ℕ) (a : Regions.Choice)
    (o : Option (Division V)) : Prop where
  init : (bank M k t a.side a.budget).Bounded (width q)
  run : Runs (width q) decoder ⟨0,bank M k t a.side a.budget⟩
    ⟨returnPC o,response M k t o⟩ 2
  halt : step (width q) decoder ⟨returnPC o,response M k t o⟩ = .halt o.isSome.toNat

omit [Fintype V] [DecidableEq V] in
private theorem decode {a : Regions.Choice} {o : Option (Division V)}
    (hw : Words (width q) M) (hk : Fits (width q) k) (ht : Fits (width q) t)
    (hs : a.side ≤ 2) (hb : a.budget ≤ k)
    (he : match o with | none => a.side = 0 | some p => a.side ≠ 0 ∧ a.budget = p.budget) :
    Reply q M k t a o := by
  have two : Fits (width q) 2 := by
    have h : Fits 2 2 := by decide
    exact h.mono (by unfold width; omega)
  have fits : (bank M k t a.side a.budget).Bounded (width q) := by
    refine ⟨?_,hw⟩
    intro i
    fin_cases i
    · exact fits_zero _
    · exact two.of_le (by decide : 1 ≤ 2)
    · exact hk
    · exact ht
    · exact two.of_le hs
    · exact hk.of_le hb
  let z := bank M k t a.side a.budget
  cases o with
  | none =>
    change a.side = 0 at he
    have test : Next (width q) decoder ⟨0,z⟩ ⟨3,z⟩ := by
      unfold Next
      rw [step_branch (c := .eq 4 0) (t := 3) rfl,if_pos (show (Cond.eq 4 0).Holds z from he)]
    have zero : Next (width q) decoder ⟨3,z⟩ ⟨4,bank M k t 0 0⟩ := by
      refine step_op (s := ⟨3,z⟩) (o := .copy 5 0) rfl ?_
      rw [Op.eval_copy]
      apply congrArg some
      refine Data.ext ?_ rfl
      funext i; fin_cases i <;> first | rfl | exact he
    exact ⟨fits,.head _ _ _ _ test (.single zero),
      step_halt (s := ⟨4,bank M k t 0 0⟩) (i := 4) rfl⟩
  | some p =>
    change a.side ≠ 0 ∧ a.budget = p.budget at he
    have test : Next (width q) decoder ⟨0,z⟩ ⟨1,z⟩ := by
      unfold Next
      rw [step_branch (c := .eq 4 0) (t := 3) rfl,if_neg (show ¬(Cond.eq 4 0).Holds z from he.1)]
    have one : Next (width q) decoder ⟨1,z⟩ ⟨2,bank M k t 1 p.budget⟩ := by
      refine step_op (s := ⟨1,z⟩) (o := .copy 4 1) rfl ?_
      rw [Op.eval_copy]
      apply congrArg some
      refine Data.ext ?_ rfl
      funext i; fin_cases i <;> first | rfl | exact he.2
    exact ⟨fits,.head _ _ _ _ test (.single one),
      step_halt (s := ⟨2,bank M k t 1 p.budget⟩) (i := 4) rfl⟩


private theorem decision (k : ℕ) (l r u v : Bool) :
    (Regions.choose k l r u v).side ≤ 2 ∧ (Regions.choose k l r u v).budget ≤ k := by
  cases l <;> cases r <;> cases u <;> cases v <;> simp [Regions.choose]

theorem handoff (hd : d.Valid) (hw : Words (width q) M)
    (hk : Fits (width q) k) (ht : Fits (width q) t)
    {o : Option (Division V)} (h : (d.regions k S B R Y).val.1 = o) :
    Reply q M k t (Regions.choice d k (Regions.masks d S B R Y)) o := by
  let z := Regions.masks d S B R Y
  let a := Regions.choice d k z
  have ha : a.side ≤ 2 ∧ a.budget ≤ k :=
    decision k (d.acyclicRegion z.left).val (d.acyclicRegion z.right).val
      (d.acyclicRegion z.restL).val (d.acyclicRegion z.restR).val
  refine decode hw hk ht ha.1 ha.2 ?_
  have he : (Regions.decode z a).1 = o := (congrArg Prod.fst
    (Regions.agreement hd k S B R Y)).trans h
  rw [← he]
  change match (Regions.decode z a).1 with
    | none => a.side = 0
    | some p => a.side ≠ 0 ∧ a.budget = p.budget
  by_cases hz : a.side = 0 <;> simp [Regions.decode,hz]


private theorem tested {x : Bool} (h : Regions.Tested q M N key d S x) :
    x = (d.acyclicRegion S).val := by
  have he := (Prod.mk.inj (Option.some.inj (h.result.symm.trans h.computed.halt))).1
  cases x <;> cases hr : (d.acyclicRegion S).val <;> simp [hr] at he ⊢

/-- The choice used by the adapter is the side halted with by the
selector itself and the budget in its register 7. The four input bits
come from the returns of the region tests on the same sequence of memories. -/
theorem selector (call : Regions.Computed q M N key d k S B R Y) :
    let z := Regions.masks d S B R Y
    let a := Regions.choice d k z
    ∃ y i, i+1 ≤ 6 ∧
      Runs (width q) Regions.program (Regions.entry N k (d.acyclicRegion z.left).val
        (d.acyclicRegion z.right).val (d.acyclicRegion z.restL).val (d.acyclicRegion z.restR).val)
        y i ∧
      step (width q) Regions.program y = .halt a.side ∧
      y.data.mem = N ∧ y.data.regs 7 = a.budget ∧ y.data.regs 8 = a.keep := by
  obtain ⟨_,_,_,_,l,r,u,v,_,hl,hr,hu,hv,_,sel,_⟩ := call.trace
  rw [tested hl,tested hr,tested hu,tested hv] at sel
  obtain ⟨pc,i,hi,go,halt⟩ := sel.trace
  exact ⟨_,i,hi,go,halt,rfl,rfl,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem Reply.interpreted {a : Regions.Choice} {o : Option (Division V)}
    (r : Reply q M k t a o) :
    Cslib.WordRAM.run (width q) decoder 3 ⟨0,bank M k t a.side a.budget⟩ = some (o.isSome.toNat,3) :=
  (Executes.of_runs r.run (Executes.halt r.halt)).run_eq

/-- The final indices count the controller instructions and the sum
of the charges for the two ports. Only a region call changes memory. -/
inductive Trace (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (v : V) (k : ℕ) :
    Mem → Mem → ℕ → Mask V → Mask V → Division V → ℕ → ℕ → Prop where
  | exhausted {M : Mem} {S B : Mask V}
      (beginLoop : Segment (width q) (start M k 0) ⟨6,bank M k 0 0 0⟩ 1)
      (sub : Segment (width q) ⟨6,bank M k 0 0 0⟩ ⟨7,bank M k 0 0 (k-1)⟩ 1)
      (halt : step (width q) program ⟨7,bank M k 0 0 (k-1)⟩ = .halt (k-1)) :
      Trace q key d v k M M 0 S B (Indexed.Data.smaller k S B) 3 0
  | failure {M : Mem} {t : ℕ} {S B : Mask V}
      (beginLoop : Segment (width q) (start M k (t+1)) ⟨1,bank M k (t+1) 0 0⟩ 1)
      (root : (d.rootPair v B k).val = none)
      (branch : Segment (width q) ⟨1,bank M k (t+1) 0 0⟩ ⟨6,bank M k (t+1) 0 0⟩ 1)
      (sub : Segment (width q) ⟨6,bank M k (t+1) 0 0⟩ ⟨7,bank M k (t+1) 0 (k-1)⟩ 1)
      (halt : step (width q) program ⟨7,bank M k (t+1) 0 (k-1)⟩ = .halt (k-1)) :
      Trace q key d v k M M (t+1) S B (Indexed.Data.smaller k S B) 4 (d.rootPair v B k).time
  | selected {M N : Mem} {t : ℕ} {S B R Y : Mask V} {p : Division V}
      (beginLoop : Segment (width q) (start M k (t+1)) ⟨1,bank M k (t+1) 0 0⟩ 1)
      (root : (d.rootPair v B k).val = some (R,Y))
      (branch : Segment (width q) ⟨1,bank M k (t+1) 1 0⟩ ⟨2,bank M k (t+1) 1 0⟩ 1)
      (call : Regions.Computed q M N key d k S B R Y)
      (region : (d.regions k S B R Y).val.1 = some p)
      (reply : Reply q N k (t+1) (Regions.choice d k (Regions.masks d S B R Y)) (some p))
      (accept : Segment (width q) ⟨2,bank N k (t+1) 1 p.budget⟩ ⟨3,bank N k (t+1) 1 p.budget⟩ 1)
      (halt : step (width q) program ⟨3,bank N k (t+1) 1 p.budget⟩ = .halt p.budget) :
      Trace q key d v k M N (t+1) S B p 7
        ((d.rootPair v B k).time+Regions.charge d k S B R Y)
  | again {M T N : Mem} {t n c : ℕ} {S B R Y : Mask V} {p : Division V}
      (beginLoop : Segment (width q) (start M k (t+1)) ⟨1,bank M k (t+1) 0 0⟩ 1)
      (root : (d.rootPair v B k).val = some (R,Y))
      (branch : Segment (width q) ⟨1,bank M k (t+1) 1 0⟩ ⟨2,bank M k (t+1) 1 0⟩ 1)
      (call : Regions.Computed q M T key d k S B R Y)
      (region : (d.regions k S B R Y).val.1 = none)
      (reply : Reply (V := V) q T k (t+1) (Regions.choice d k (Regions.masks d S B R Y)) none)
      (repeatLoop : Segment (width q) ⟨2,bank T k (t+1) 0 0⟩ (start T k t) 3)
      (tail : Trace q key d v k T N t (d.regions k S B R Y).val.2.1
        (d.regions k S B R Y).val.2.2 p n c) :
      Trace q key d v k M N (t+1) S B p (8+n)
        ((d.rootPair v B k).time+Regions.charge d k S B R Y+c)

private theorem call_le (hd : d.Valid) (_call : Regions.Computed q M N key d k S B R Y) :
    Regions.charge d k S B R Y ≤ 32*(d.regions k S B R Y).time :=
  Regions.charge_le hd k S B R Y

theorem Trace.correct (r : Trace q key d v k M N t S B p n c) (hd : d.Valid) :
    p = (d.rounds v k t S B).val ∧ n+c ≤ 32*(d.rounds v k t S B).time ∧ p.budget ≤ k := by
  induction r with
  | exhausted =>
    rw [Indexed.Data.rounds,Code.time_pure]
    exact ⟨rfl,by decide,Nat.sub_le _ _⟩
  | failure _ root =>
    rw [Indexed.Data.rounds,Code.val_bind,Code.time_bind]
    simp only [root,Code.time_pure]
    exact ⟨rfl,by omega,Nat.sub_le _ _⟩
  | selected _ root _ call region =>
    rw [Indexed.Data.rounds,Code.val_bind,Code.time_bind]
    simp only [root,Code.val_bind,Code.time_bind,region,Code.time_pure]
    have := call_le hd call
    exact ⟨rfl,by omega,Rounds.region_budget region⟩
  | again _ root _ call region _ _ _ ih =>
    rw [Indexed.Data.rounds,Code.val_bind,Code.time_bind]
    simp only [root,Code.val_bind,Code.time_bind,region,Code.val_step,Code.time_step]
    have := call_le hd call
    exact ⟨ih.1,by have hi := ih.2.1; omega,ih.2.2⟩

theorem Trace.preserve (r : Trace q key d v k M N t S B p n c)
    (hw : Words (width q) M) (hg : GraphAt M key d (8*q)) :
    Words (width q) N ∧ GraphAt N key d (8*q) ∧ Keep M N (stride q) (42*(q*q)) := by
  induction r with
  | exhausted | failure => exact ⟨hw,hg,Keep.refl _ _ _⟩
  | selected _ _ _ call => exact ⟨call.words,call.graph,call.keep⟩
  | again _ _ _ call _ _ _ _ ih =>
    obtain ⟨wn,gn,fr⟩ := ih call.words call.graph
    exact ⟨wn,gn,call.keep.trans fr⟩


/-- Replay a controller trace after a preceding call has changed its
memory. At every occurrence of the region port use the newly obtained
memory for all later segments, including the retry decrement. -/
theorem liftTrace (r : Rounds.Trace (width q) M d v k t S B p n c) (hd : d.Valid)
    (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (hm : Words (width q) T) (hg : GraphAt T key d (8*q)) :
    ∃ N l m, Trace q key d v k T N t S B p l m := by
  have fits := Rounds.counter_fits hv hk
  have ho : Fits (width q) 1 := fits.of_le (by omega)
  have hb : Fits (width q) k := fits.of_le (Nat.le_succ _)
  induction r generalizing T with
  | exhausted =>
    obtain ⟨sub,halt⟩ := Rounds.smaller hm ho hb (fits_zero _)
    exact ⟨T,3,0,.exhausted (Rounds.zero hm ho hb) sub halt⟩
  | @failure t S B first root =>
    have ht : Fits (width q) (t+1) := first.init.1 3
    obtain ⟨sub,halt⟩ := Rounds.smaller hm ho hb ht
    exact ⟨T,4,_,.failure (Rounds.query hm ho hb ht) root (Rounds.fail hm ho hb ht) sub halt⟩
  | @selected t S B R Y p first root _ region =>
    have ht : Fits (width q) (t+1) := first.init.1 3
    obtain ⟨N,call⟩ := Regions.execute hd hn hv hk hm hg S B R Y
    obtain ⟨accept,halt⟩ := Rounds.plan call.words ho hb ht (Rounds.region_budget region)
    exact ⟨N,7,_,.selected (Rounds.query hm ho hb ht) root (Rounds.pair hm ho hb ht)
      call region (handoff hd call.words hb ht region) accept halt⟩
  | @again t n c S B R Y p first root _ region _ _ ih =>
    have ht : Fits (width q) (t+1) := first.init.1 3
    obtain ⟨U,call⟩ := Regions.execute hd hn hv hk hm hg S B R Y
    obtain ⟨N,l,m,tail⟩ := ih call.words call.graph
    exact ⟨N,_,_,.again (Rounds.query hm ho hb ht) root (Rounds.pair hm ho hb ht)
      call region (handoff hd call.words hb ht region) (Rounds.retry call.words ho hb ht) tail⟩

/-- Allow for three output masks. The positive rounds are charged by
their total indexed time multiplied by the factor for region calls. -/
def charge (d : Indexed.Data V) (k : ℕ) :=
  SplitStart.ram d.vs.length k (d.pivot Indexed.zero).val + Pivot.charge d +
    PivotReply.cost (d.pivot Indexed.zero).val + 32*SplitPivot.rounds d k + 3 * Publish.cost d

theorem charge_le (hd : d.Valid) (k : ℕ) :
    charge d k ≤ 40*(d.split k).time := by
  rw [charge,SplitStart.indexed_time hd k,
    show SplitStart.residual d k = (d.pivot Indexed.zero).time + SplitPivot.rounds d k from rfl]
  have h := Pivot.charge_sharp d
  have hu := PivotReply.cost_le (d.pivot Indexed.zero).val
  unfold Publish.cost
  cases e : (d.pivot Indexed.zero).val with
  | none =>
    rw [e] at hu
    simp only [SplitStart.ram]
    split <;> omega
  | some v =>
    rw [e] at hu
    simp only [SplitStart.ram]
    split <;> split <;> omega

/-- Only a positive-budget pivot branch can call the region routines. -/
def Continuation (q : ℕ) (T N : Mem) (key : V → ℕ) (d : Indexed.Data V) (k : ℕ) :=
  match (d.pivot Indexed.zero).val with
  | none => N = T
  | some v => if k = 0 then N = T else
    ∃ p n c, Trace q key d v k T N (k+1) (Indexed.single v)
        (Indexed.diff Indexed.one (Indexed.single v)) p n c ∧
      (d.split k).val = some p ∧ n+c ≤ 32*SplitPivot.rounds d k

structure Started (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (k : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  dag : (d.pivot Indexed.zero).val = none →
    Store.Parent N q key d ⟨Indexed.zero,Indexed.zero,Indexed.zero,k⟩
  trace : ∃ T, Rounds.Started q M T key d k ∧ Continuation q T N key d k

theorem Started.ready (e : Started q M N key d k)
    (h : (d.pivot Indexed.zero).val = none ∨ k = 0) :
    SplitStart.Ready N q key d k (d.pivot Indexed.zero).val := by
  obtain ⟨T,st,next⟩ := e.trace
  have eq : N = T := by
    unfold Continuation at next
    rcases h with hp|hk
    · rw [hp] at next
      exact next
    · cases hp : (d.pivot Indexed.zero).val <;> simpa only [hp,hk,↓reduceIte] using next
  rw [eq]
  exact st.ready

theorem lift (st : Rounds.Started q M T key d k) (hd : d.Valid)
    (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q) :
    ∃ N, Started q M N key d k := by
  have fr : Keep M T (stride q) (42*(q*q)) :=
    st.keep.sub (by unfold stride; omega) (by unfold Pivot.base; omega)
  have dag : (d.pivot Indexed.zero).val = none →
      Store.Parent T q key d ⟨Indexed.zero,Indexed.zero,Indexed.zero,k⟩ := by
    intro h
    have ready := st.ready
    rw [h] at ready
    exact ready
  cases h : (d.pivot Indexed.zero).val with
  | none => exact ⟨T,st.words,st.graph,fr,dag,T,st,by simp [Continuation,h]⟩
  | some v =>
    by_cases hz : k = 0
    · exact ⟨T,st.words,st.graph,fr,dag,T,st,by simp [Continuation,h,hz]⟩
    obtain ⟨p,n,c,r,eq,_⟩ := st.result hd h hz
    obtain ⟨N,l,m,go⟩ := liftTrace r hd hn hv hk st.words st.graph
    obtain ⟨hn',hg,frame⟩ := go.preserve st.words st.graph
    refine ⟨N,hn',hg,fr.trans frame,by simp [h],T,st,?_⟩
    simp only [Continuation,h,hz,↓reduceIte]
    refine ⟨p,l,m,go,eq,?_⟩
    simpa only [SplitPivot.rounds,h,hz,↓reduceIte] using (go.correct hd).2.1

theorem execute (hm : Words (width q) M) (hd : d.Valid) (hn : Keys.Names key q)
    (hg : GraphAt M key d (8*q)) (hv : d.vol ≤ q) (hk : k ≤ q) :
    ∃ N, Started q M N key d k := by
  obtain ⟨T,st⟩ := SplitPivot.execute hm hd hn hg hv hk
  exact lift (Rounds.lift st hv hk) hd hn hv hk

end DFVS.Flat.RegionRounds
