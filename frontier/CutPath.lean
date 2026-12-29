import CutPick

/-!
# The query path on an isolated graph

All queries use the same memory. A positive internal query leaves the
side at zero and the current exclusions at 5q. Build its boundary above
the saved frames, scan for the first pivot and perform the chosen store.
The ticket is supplied a bit at a time. No ticket fits-in-one-word
hypothesis is needed.
-/
namespace DFVS.Flat.CutPath
open Cslib.WordRAM
open Induce (Mem)
open Slots (Keep GraphAt BankAt Words width)
open Indexed (Mask Code cup diff single zero)
open Pivot (base)
open CutStage (Stable)

variable {V : Type} [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ} {M N : Mem}
  {A W S T U I D : Mask V} {q p m j : ℕ}

def boundaryCost (d : Indexed.Data V) := SccReset.cost d + Gates.cost .boundary d

omit [DecidableEq V] in
theorem boundary_eq (d : Indexed.Data V) : boundaryCost d = 6*d.vs.length+15*d.es.length+4 := by
  unfold boundaryCost SccReset.cost Gates.cost
  simp only [Gates.pairs,if_true]
  omega

def selected (d : Indexed.Data V) (A D : Mask V) := CutPick.pivot d (d.boundary A).val D

def includeSide (A : Mask V) (j : ℕ) (v : V) : Mask V :=
  if j%2 = 0 then cup (single v) A else A

def exclude (D : Mask V) (j : ℕ) (v : V) : Mask V :=
  if j%2 = 0 then D else cup (single v) D

structure Inspected (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (A D : Mask V) (j : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  stable : Stable q M N
  leaf : selected d A D = none → BankAt N key A 0
  child : ∀ v, selected d A D = some v →
    BankAt N key (includeSide A j v) 0 ∧ BankAt N key (exclude D j v) (5*q)
  trace : ∃ P, RegionStage.Stage q key d M P (base q) (boundaryCost d) (d.boundary A).val ∧
    CutPick.Picked q P N key d (d.boundary A).val D j

theorem inspect (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (ha : BankAt M key A 0) (hb : BankAt M key D (5*q)) (j : ℕ) :
    ∃ N, Inspected q M N key d A D j := by
  have low := Pivot.low (lt_of_lt_of_le (Nat.succ_pos _) hv : 0 < q)
  obtain ⟨P,f⟩ := RegionStage.applyGate (c := base q) hd hn hv hm hg .boundary ha ha
    (by omega) (by omega) le_rfl (by unfold RegionStage.base; omega) (Gates.boundary hd A)
  have a := f.carry hn ha (by omega)
  have b := f.carry hn hb (by omega)
  obtain ⟨N,g⟩ := CutPick.execute hn hv f.words f.graph f.output b j
  refine ⟨N,g.words,g.graph,(f.frame.keep (.inl le_rfl)).trans (g.frame.keep (.inr (by omega))),
    ?_,fun _ h => g.child hn a b h,P,f,g⟩
  intro h
  unfold selected at h
  rw [g.write,h,CutPick.put]
  exact a

variable [Fintype V]

/-- Branches stop immediately on failure or a missing pivot, even if
many bits remain. The last query itself has no pivot scan. -/
def Trace (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W S T U : Mask V) (p : ℕ) :
    ℕ → Mask V → Mask V → ℕ → Mem → Mem → Prop
  | 0, i, b, _, M, N => FarSide.Computed q M N key d W S T U p i b
  | m+1, i, b, j, M, N =>
    ∃ P, FarSide.Computed q M P key d W S T U p i b ∧
      match (d.query W S T U p i b).val with
      | none => N = P
      | some a =>
        ∃ R, Inspected q P R key d a b j ∧
          match selected d a b with
          | none => N = R
          | some v => Trace q key d W S T U p m (includeSide a j v) (exclude b j v) (j/2) R N

structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W S T U : Mask V) (p m : ℕ) (I D : Mask V) (j : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  stable : Stable q M N
  result : ∀ a, (d.path W S T U p m I D j).val = some a → BankAt N key a 0
  trace : Trace q key d W S T U p m I D j M N

theorem executeWide (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hp : p ≤ 2*q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (W S T U : Mask V) (m : ℕ) (I D : Mask V) (j : ℕ) :
    ∃ N, Computed q M N key d W S T U p m I D j := by
  induction m generalizing I D j M with
  | zero =>
    obtain ⟨P,f⟩ := FarSide.executeWide hd hn hv hp hm hg W S T U I D
    exact ⟨P,f.words,f.graph,(CutStage.far_frame hn f).1,by rw [Indexed.Data.path]; exact f.result,f⟩
  | succ m ih =>
    obtain ⟨P,f⟩ := FarSide.executeWide hd hn hv hp hm hg W S T U I D
    obtain ⟨stable,b⟩ := CutStage.far_frame hn f
    cases h : (d.query W S T U p I D).val with
    | none =>
      refine ⟨P,f.words,f.graph,stable,?_,P,f,?_⟩
      · simp [Indexed.Data.path,h]
      · rw [h]
    | some a =>
      obtain ⟨R,r⟩ := inspect hd hn hv f.words f.graph (f.result a h) b j
      cases x : selected d a D with
      | none =>
        refine ⟨R,r.words,r.graph,stable.trans r.stable,?_,P,f,?_⟩
        · have e := r.leaf x
          unfold selected CutPick.pivot at x
          simpa only [Indexed.Data.path,Code.val_bind,h,x,Code.val_pure,
            Option.some.injEq,forall_eq'] using e
        · rw [h]; exact ⟨R,r,by rw [x]⟩
      | some v =>
        obtain ⟨N,s⟩ := ih r.words r.graph (includeSide a j v) (exclude D j v) (j/2)
        refine ⟨N,s.words,s.graph,(stable.trans r.stable).trans s.stable,?_,P,f,?_⟩
        · unfold selected CutPick.pivot at x
          have e := s.result
          by_cases l : j%2 = 0 <;> simpa only [Indexed.Data.path,Code.val_bind,h,x,l,if_true,
            if_false,hd.materialize,includeSide,exclude] using e
        · rw [h]; exact ⟨R,r,by rw [x]; exact s.trace⟩

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hp : p ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (W S T U : Mask V) (m : ℕ) (I D : Mask V) (j : ℕ) :
    ∃ N, Computed q M N key d W S T U p m I D j :=
  executeWide hd hn hv (by omega) hm hg W S T U m I D j

/-- The first field counts the exact indexed time of the queries
alone. The second also includes the indexed primitives replaced
between queries. The last field records the RAM allowance. -/
structure Meter where
  query : ℕ
  removed : ℕ
  ram : ℕ

def Meter.empty : Meter := ⟨0,0,0⟩

def Meter.add (a b : Meter) : Meter :=
  ⟨a.query+b.query,a.removed+b.removed,a.ram+b.ram⟩

def Meter.charge (a : Meter) (t : ℕ) := t-a.removed+a.ram

structure Paid (a : Meter) (t s : ℕ) : Prop where
  query_le : a.query ≤ a.removed
  removed_le : a.removed ≤ t
  ram_le : a.ram+s ≤ 30*a.removed

variable {a b : Meter} {s t l r : ℕ}

theorem Paid.charge (h : Paid a t s) : a.charge t+s ≤ 30*t := by
  have := h.removed_le
  have := h.ram_le
  unfold Meter.charge; omega

theorem Paid.empty (t : ℕ) : Paid Meter.empty t 0 :=
  ⟨le_rfl,Nat.zero_le _,le_rfl⟩

theorem Paid.weaken (h : Paid a t s) (ht : t ≤ l) (hs : r ≤ s) : Paid a l r :=
  ⟨h.query_le,h.removed_le.trans ht,(Nat.add_le_add_left hs _).trans h.ram_le⟩

theorem Paid.add (h : Paid a t s) (g : Paid b l r) : Paid (a.add b) (t+l) (s+r) := by
  refine ⟨Nat.add_le_add h.query_le g.query_le,Nat.add_le_add h.removed_le g.removed_le,?_⟩
  have := h.ram_le
  have := g.ram_le
  simp only [Meter.add]
  omega

def query (d : Indexed.Data V) (W S T U : Mask V) (p : ℕ) (I D : Mask V) : Meter :=
  let t := (d.query W S T U p I D).time
  ⟨t,t,FarSide.charge d W S T U p I D⟩

def extra (d : Indexed.Data V) := 60*d.vs.length+60

theorem query_paid (d : Indexed.Data V) (W S T U : Mask V) (p : ℕ) (I D : Mask V) :
    Paid (query d W S T U p I D) (d.query W S T U p I D).time (extra d) := by
  refine ⟨le_rfl,le_rfl,?_⟩
  simp only [query,extra,FarSide.charge,FarSide.cost,FarSide.time_eq,
    FlowFee.charge_eq,FlowFee.time_eq,Indexed.Data.nodes_length]
  split <;> omega

def scanTime (d : Indexed.Data V) (A D : Mask V) :=
  (d.boundary A).time + (d.find (diff (d.boundary A).val D)).time

def scan (d : Indexed.Data V) (A D : Mask V) : Meter :=
  ⟨0,scanTime d A D,boundaryCost d+CutPick.cost d⟩

def mark (d : Indexed.Data V) : Meter := ⟨0,2*d.vs.length+1,0⟩

omit [Fintype V] in
theorem scan_paid (d : Indexed.Data V) (A D : Mask V) :
    Paid (scan d A D) (scanTime d A D) 0 := by
  refine ⟨Nat.zero_le _,le_rfl,?_⟩
  simp only [scan,scanTime,boundary_eq,CutPick.cost,
    Indexed.Data.time_boundary,Indexed.Data.time_find]
  omega

omit [Fintype V] [DecidableEq V] in
theorem mark_paid (d : Indexed.Data V) : Paid (mark d) (2*d.vs.length+1) 0 :=
  ⟨Nat.zero_le _,le_rfl,Nat.zero_le _⟩

def meter (d : Indexed.Data V) (W S T U : Mask V) (p : ℕ) :
    ℕ → Mask V → Mask V → ℕ → Meter
  | 0, i, b, _ => query d W S T U p i b
  | m+1, i, b, j =>
    let z := query d W S T U p i b
    match (d.query W S T U p i b).val with
    | none => z
    | some a =>
      let y := z.add (scan d a b)
      match selected d a b with
      | none => y
      | some v => (y.add (mark d)).add
          (meter d W S T U p m (includeSide a j v) (exclude b j v) (j/2))

theorem paid (hd : d.Valid) (W S T U : Mask V) (p m : ℕ) (I D : Mask V) (j : ℕ) :
    Paid (meter d W S T U p m I D j) (d.path W S T U p m I D j).time (extra d) := by
  induction m generalizing I D j with
  | zero =>
    rw [meter,Indexed.Data.path]
    exact query_paid _ _ _ _ _ _ _ _
  | succ m ih =>
    have f := query_paid d W S T U p I D
    rw [meter,Indexed.Data.path,Code.time_bind]
    cases h : (d.query W S T U p I D).val with
    | none => exact f.weaken (by simp only [Code.time_pure]; omega) le_rfl
    | some a =>
      have g := f.add (scan_paid d a D)
      simp only [Code.time_bind]
      cases x : selected d a D with
      | none =>
        dsimp only
        unfold selected CutPick.pivot at x
        rw [x]
        exact g.weaken (by rw [scanTime]; omega) le_rfl
      | some v =>
        have k := (g.add (mark_paid d)).add (ih (includeSide a j v) (exclude D j v) (j/2))
        dsimp only
        unfold selected CutPick.pivot at x
        rw [x]
        apply k.weaken
        · unfold scanTime includeSide exclude
          split <;> simp only [Code.time_bind,Indexed.Data.time_materialize,hd.materialize] <;> omega
        · omega

def side (d : Indexed.Data V) (W S T U : Mask V) (p j : ℕ) :=
  meter d W S T U p (2*p) zero zero j

theorem side_paid (hd : d.Valid) (W S T U : Mask V) (p j : ℕ) :
    Paid (side d W S T U p j) (d.side W S T U p j).time (extra d) :=
  paid hd W S T U p (2*p) zero zero j

end DFVS.Flat.CutPath
