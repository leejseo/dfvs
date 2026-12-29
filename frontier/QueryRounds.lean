import RootQuery
import RegionRounds

/-!
# Connecting the root query to the region calls

The controller runs on the memory returned by each port. After a successful
query the masks passed to the region routine are read from the query's two
output banks. On a retry the next query starts on the last region memory.
The routines for the pivot, selector reply and output publication keep their
previous charges.
-/
namespace DFVS.Flat.QueryRounds
open Cslib.WordRAM
open Induce (Mem)
open Slots (GraphAt Keep Words width stride)
open Indexed (Mask Division Code)
open Rounds (Segment start bank program)

variable {V : Type} {q k t n c : ℕ} {key : V → ℕ} {d : Indexed.Data V} {v : V}
  {M N T P : Mem} {S B R Y : Mask V} {p : Division V} {o : Option (Division V)}

variable [Fintype V] [DecidableEq V]

/-- Register 4 at the first port is the success bit of the capped flow.
The median is needed for the payload only. -/
theorem flag (u : RootQuery.Computed q M P key d v B k) (hd : d.Valid) :
    (RootQuery.flow d v B k).val.isSome = (d.rootPair v B k).val.isSome := by
  rw [← u.read hd,Option.isSome_map]

/-- One successful query and its region call. The branch at PC 1
separates them and runs on the intermediate memory P. -/
structure Ports (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (v : V) (k : ℕ)
    (M P N : Mem) (t : ℕ) (S B R Y : Mask V) (o : Option (Division V)) : Prop where
  beginLoop : Segment (width q) (start M k (t+1)) ⟨1,bank M k (t+1) 0 0⟩ 1
  query : RootQuery.Computed q M P key d v B k
  root : (d.rootPair v B k).val = some (R,Y)
  branch : Segment (width q) ⟨1,bank P k (t+1) (RootQuery.flow d v B k).val.isSome.toNat 0⟩
    ⟨2,bank P k (t+1) 1 0⟩ 1
  region : Regions.Computed q P N key d k S B (RootQuery.output P key q).1 (RootQuery.output P key q).2
  answer : (d.regions k S B R Y).val.1 = o
  reply : RegionRounds.Reply q N k (t+1) (Regions.choice d k (Regions.masks d S B R Y)) o

theorem Ports.inputs (a : Ports q key d v k M P N t S B R Y o) :
    RootQuery.output P key q = (R,Y) := by
  obtain ⟨l,r⟩ := a.query.result R Y a.root
  exact RootQuery.output_eq l r

theorem Ports.called (a : Ports q key d v k M P N t S B R Y o) :
    Regions.Computed q P N key d k S B R Y := by
  simpa only [a.inputs] using a.region

theorem Ports.keep (a : Ports q key d v k M P N t S B R Y o) :
    Keep M N (stride q) (42*(q*q)) := a.query.keep.trans a.region.keep

/-- The selector and reply adapter are run with the bits for these
very masks, on the memory left by the region tests. -/
theorem Ports.decoded (a : Ports q key d v k M P N t S B R Y o) :
    let z := Regions.masks d S B R Y
    let b := Regions.choice d k z
    ∃ y i, i+1 ≤ 6 ∧
      Runs (width q) Regions.program (Regions.entry N k (d.acyclicRegion z.left).val
        (d.acyclicRegion z.right).val (d.acyclicRegion z.restL).val (d.acyclicRegion z.restR).val)
        y i ∧
      step (width q) Regions.program y = .halt b.side ∧
      y.data.mem = N ∧ y.data.regs 7 = b.budget ∧ y.data.regs 8 = b.keep ∧
      run (width q) RegionRounds.decoder 3 ⟨0,bank N k (t+1) b.side b.budget⟩ =
        some (o.isSome.toNat,3) := by
  obtain ⟨y,i,hi,r,h,m,u,f⟩ := RegionRounds.selector a.called
  exact ⟨y,i,hi,r,h,m,u,f,a.reply.interpreted⟩

private theorem ports (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (ht : Fits (width q) (t+1))
    (root : (d.rootPair v B k).val = some (R,Y)) (answer : (d.regions k S B R Y).val.1 = o) :
    ∃ P N, Ports q key d v k M P N t S B R Y o := by
  have ho : Fits (width q) 1 := ht.of_le (by omega)
  have hb := (Rounds.counter_fits hv hk).of_le (Nat.le_succ _)
  obtain ⟨P,u⟩ := RootQuery.execute hd hn hv hk hm hg v B
  obtain ⟨N,r⟩ := Regions.execute hd hn hv hk u.words u.graph S B (RootQuery.output P key q).1 (RootQuery.output P key q).2
  refine ⟨P,N,Rounds.query hm ho hb ht,u,root,?_,r,answer,
    RegionRounds.handoff hd r.words hb ht answer⟩
  rw [flag u hd,root]
  exact Rounds.pair u.words ho hb ht

/-- Count controller and decoder instructions separately from the
charges for the two calls. A failed query also returns a memory. -/
inductive Trace (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (v : V) (k : ℕ) :
    Mem → Mem → ℕ → Mask V → Mask V → Division V → ℕ → ℕ → Prop where
  | exhausted {M : Mem} {S B : Mask V}
      (beginLoop : Segment (width q) (start M k 0) ⟨6,bank M k 0 0 0⟩ 1)
      (sub : Segment (width q) ⟨6,bank M k 0 0 0⟩ ⟨7,bank M k 0 0 (k-1)⟩ 1)
      (halt : step (width q) program ⟨7,bank M k 0 0 (k-1)⟩ = .halt (k-1)) :
      Trace q key d v k M M 0 S B (Indexed.Data.smaller k S B) 3 0
  | failure {M N : Mem} {t : ℕ} {S B : Mask V}
      (beginLoop : Segment (width q) (start M k (t+1)) ⟨1,bank M k (t+1) 0 0⟩ 1)
      (query : RootQuery.Computed q M N key d v B k)
      (root : (d.rootPair v B k).val = none)
      (branch : Segment (width q) ⟨1,bank N k (t+1) (RootQuery.flow d v B k).val.isSome.toNat 0⟩
        ⟨6,bank N k (t+1) 0 0⟩ 1)
      (sub : Segment (width q) ⟨6,bank N k (t+1) 0 0⟩ ⟨7,bank N k (t+1) 0 (k-1)⟩ 1)
      (halt : step (width q) program ⟨7,bank N k (t+1) 0 (k-1)⟩ = .halt (k-1)) :
      Trace q key d v k M N (t+1) S B (Indexed.Data.smaller k S B) 4 (RootQuery.charge d v B k)
  | selected {M P N : Mem} {t : ℕ} {S B R Y : Mask V} {p : Division V}
      (calls : Ports q key d v k M P N t S B R Y (some p))
      (accept : Segment (width q) ⟨2,bank N k (t+1) 1 p.budget⟩ ⟨3,bank N k (t+1) 1 p.budget⟩ 1)
      (halt : step (width q) program ⟨3,bank N k (t+1) 1 p.budget⟩ = .halt p.budget) :
      Trace q key d v k M N (t+1) S B p 7
        (RootQuery.charge d v B k+Regions.charge d k S B R Y)
  | again {M P T N : Mem} {t n c : ℕ} {S B R Y : Mask V} {p : Division V}
      (calls : Ports q key d v k M P T t S B R Y none)
      (repeatLoop : Segment (width q) ⟨2,bank T k (t+1) 0 0⟩ (start T k t) 3)
      (tail : Trace q key d v k T N t (d.regions k S B R Y).val.2.1
        (d.regions k S B R Y).val.2.2 p n c) :
      Trace q key d v k M N (t+1) S B p (8+n)
        (RootQuery.charge d v B k+Regions.charge d k S B R Y+c)

theorem Trace.correct (r : Trace q key d v k M N t S B p n c) (hd : d.Valid) :
    p = (d.rounds v k t S B).val ∧ n+c ≤ 32*(d.rounds v k t S B).time ∧ p.budget ≤ k := by
  induction r with
  | exhausted =>
    rw [Indexed.Data.rounds,Code.time_pure]
    exact ⟨rfl,by decide,Nat.sub_le _ _⟩
  | @failure M N t S B _ _ root =>
    have hq := RootQuery.charge_le hd v B k
    rw [Indexed.Data.rounds,Code.val_bind,Code.time_bind]
    simp only [root,Code.time_pure]
    exact ⟨rfl,by omega,Nat.sub_le _ _⟩
  | @selected M P N t S B R Y p a =>
    have hq := RootQuery.charge_le hd v B k
    have hr := Regions.charge_le hd k S B R Y
    rw [Indexed.Data.rounds,Code.val_bind,Code.time_bind]
    simp only [a.root,Code.val_bind,Code.time_bind,a.answer,Code.time_pure]
    exact ⟨rfl,by omega,Rounds.region_budget a.answer⟩
  | @again M P T N t n c S B R Y p a _ _ ih =>
    have hq := RootQuery.charge_le hd v B k
    have hr := Regions.charge_le hd k S B R Y
    rw [Indexed.Data.rounds,Code.val_bind,Code.time_bind]
    simp only [a.root,Code.val_bind,Code.time_bind,a.answer,Code.val_step,Code.time_step]
    exact ⟨ih.1,by have := ih.2.1; omega,ih.2.2⟩

theorem Trace.preserve (r : Trace q key d v k M N t S B p n c)
    (hw : Words (width q) M) (hg : GraphAt M key d (8*q)) :
    Words (width q) N ∧ GraphAt N key d (8*q) ∧ Keep M N (stride q) (42*(q*q)) := by
  induction r with
  | exhausted => exact ⟨hw,hg,Keep.refl _ _ _⟩
  | failure _ a => exact ⟨a.words,a.graph,a.keep⟩
  | selected a => exact ⟨a.region.words,a.region.graph,a.keep⟩
  | again a _ _ ih =>
    obtain ⟨wn,gn,fr⟩ := ih a.region.words a.region.graph
    exact ⟨wn,gn,a.keep.trans fr⟩

theorem Trace.exit (r : Trace q key d v k M N t S B p n c) :
    ∃ pc i h, (pc = 3 ∨ pc = 7) ∧
      (bank N k i h p.budget).Bounded (width q) ∧
      step (width q) program ⟨pc,bank N k i h p.budget⟩ = .halt p.budget := by
  induction r with
  | exhausted _ sub halt | failure _ _ _ _ sub halt =>
    exact ⟨7,_,_,.inr rfl,sub.run.bounded sub.init,halt⟩
  | selected _ accept halt => exact ⟨3,_,_,.inl rfl,accept.run.bounded accept.init,halt⟩
  | again _ _ _ ih => exact ih

/-- Lift the indexed control flow, allowing all successful calls to
change the current memory before the next controller instruction. -/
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
    obtain ⟨N,u⟩ := RootQuery.execute hd hn hv hk hm hg v B
    obtain ⟨sub,halt⟩ := Rounds.smaller u.words ho hb ht
    refine ⟨N,4,_,.failure (Rounds.query hm ho hb ht) u root ?_ sub halt⟩
    rw [flag u hd,root]
    exact Rounds.fail u.words ho hb ht
  | @selected t S B R Y p first root _ region =>
    have ht : Fits (width q) (t+1) := first.init.1 3
    obtain ⟨P,N,a⟩ := ports hd hn hv hk hm hg ht root region
    obtain ⟨accept,halt⟩ := Rounds.plan a.region.words ho hb ht (Rounds.region_budget region)
    exact ⟨N,7,_,.selected a accept halt⟩
  | @again t n c S B R Y p first root _ region _ _ ih =>
    have ht : Fits (width q) (t+1) := first.init.1 3
    obtain ⟨P,U,a⟩ := ports hd hn hv hk hm hg ht root region
    obtain ⟨N,l,m,tail⟩ := ih a.region.words a.region.graph
    exact ⟨N,_,_,.again a (Rounds.retry a.region.words ho hb ht) tail⟩

/-- The two replacement factors fit within the old rounds allowance. -/
def charge (d : Indexed.Data V) (k : ℕ) := RegionRounds.charge d k

theorem charge_le (hd : d.Valid) (k : ℕ) :
    charge d k ≤ 40*(d.split k).time := RegionRounds.charge_le hd k

def Continuation (q : ℕ) (T N : Mem) (key : V → ℕ) (d : Indexed.Data V) (k : ℕ) : Prop :=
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
  cases h : (d.pivot Indexed.zero).val with
  | none =>
    have ready := st.ready
    rw [h] at ready
    exact ⟨T,st.words,st.graph,fr,fun _ => ready,T,st,by simp [Continuation,h]⟩
  | some v =>
    by_cases hz : k = 0
    · exact ⟨T,st.words,st.graph,fr,by simp [h],T,st,by simp [Continuation,h,hz]⟩
    obtain ⟨p,n,c,r,eq,_⟩ := st.result hd h hz
    obtain ⟨N,l,m,go⟩ := liftTrace r hd hn hv hk st.words st.graph
    obtain ⟨wn,gn,frame⟩ := go.preserve st.words st.graph
    refine ⟨N,wn,gn,fr.trans frame,by simp [h],T,st,?_⟩
    simp only [Continuation,h,hz,↓reduceIte]
    refine ⟨p,l,m,go,eq,?_⟩
    simpa only [SplitPivot.rounds,h,hz,↓reduceIte] using (go.correct hd).2.1

theorem execute (hm : Words (width q) M) (hd : d.Valid) (hn : Keys.Names key q)
    (hg : GraphAt M key d (8*q)) (hv : d.vol ≤ q) (hk : k ≤ q) :
    ∃ N, Started q M N key d k := by
  obtain ⟨T,st⟩ := SplitPivot.execute hm hd hn hg hv hk
  exact lift (Rounds.lift st hv hk) hd hn hv hk

end DFVS.Flat.QueryRounds
