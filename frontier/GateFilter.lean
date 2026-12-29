import GateWitness

/-!
# Witness scans in the order of the terminal tests

The indexed traversal of subsets and the countdown over path tickets
remain at the callback interface. Both the memory proof and the charge
follow exactly its short-circuiting list of queries.
-/
namespace DFVS.Flat.GateFilter
open Induce (Mem)
open Slots (GraphAt Words width)
open Indexed (Mask Code zero)
open CutStage (Stable)
open CutPath (Meter Paid)

variable {V : Type} [DecidableEq V] [Fintype V] {d : Indexed.Data V} {key : V → ℕ} {M N : Mem}
  {W S T B : Mask V} {q p j s : ℕ}

structure Done (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (M N : Mem) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  stable : Stable q M N

def Witnesses (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W S T : Mask V)
    (p : ℕ) (B : Mask V) : ℕ → Mem → Mem → Prop
  | 0, M, N => N = M
  | j+1, M, N => ∃ P, GateWitness.Computed q M P key d W S T p B j ∧
    if (d.witness W S T p B j).val then N = P else Witnesses q key d W S T p B j P N

def anyMeter (d : Indexed.Data V) (W S T : Mask V) (p : ℕ) (B : Mask V) : ℕ → Meter
  | 0 => Meter.empty
  | j+1 =>
    let a := GateWitness.meter d W S T p B j
    if (d.witness W S T p B j).val then a else a.add (anyMeter d W S T p B j)

theorem any_paid (hd : d.Valid) (W S T : Mask V) (p : ℕ) (B : Mask V) (j : ℕ) :
    Paid (anyMeter d W S T p B j) (Indexed.Data.anyPath (d.witness W S T p B) j).time 0 := by
  induction j with
  | zero => exact Paid.empty _
  | succ j ih =>
    have h := GateWitness.paid hd W S T p B j
    rw [anyMeter,Indexed.Data.anyPath,Code.time_bind]
    split
    · exact h.weaken (by omega) le_rfl
    · exact (h.add ih).weaken (by omega) le_rfl

theorem witnesses (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hp : p ≤ 2*q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (W S T B : Mask V) (j : ℕ) :
    ∃ N, Done q key d M N ∧ Witnesses q key d W S T p B j M N := by
  induction j generalizing M with
  | zero => exact ⟨M,⟨hm,hg,Stable.refl _ _⟩,rfl⟩
  | succ j ih =>
    obtain ⟨P,t⟩ := GateWitness.execute hd hn hv hp hm hg W S T B j
    by_cases b : (d.witness W S T p B j).val = true
    · exact ⟨P,⟨t.words,t.graph,t.stable⟩,P,t,by rw [if_pos b]⟩
    obtain ⟨N,n,r⟩ := ih t.words t.graph
    exact ⟨N,⟨n.words,n.graph,t.stable.trans n.stable⟩,P,t,by rw [if_neg b]; exact r⟩

def Test (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W S T : Mask V)
    (p s : ℕ) (B : Mask V) (M N : Mem) :=
  ∃ P, GateWitness.Counted q M P key d B ∧
    if (d.card B).val = s then Witnesses q key d W S T p B (4^p) P N else N = P

def testMeter (d : Indexed.Data V) (W S T : Mask V) (p s : ℕ) (B : Mask V) :=
  let c := GateWitness.countMeter d B
  if (d.card B).val = s then c.add (anyMeter d W S T p B (4^p)) else c

theorem test_paid (hd : d.Valid) (W S T : Mask V) (p s : ℕ) (B : Mask V) :
    Paid (testMeter d W S T p s B) (d.test W S T p s B).time 0 := by
  have c := GateWitness.count_paid d B
  rw [testMeter,Indexed.Data.test,Code.time_bind]
  split
  · rw [Code.time_bind,Indexed.Data.val_radix]
    exact (c.add (any_paid hd W S T p B (4^p))).weaken (by omega) (Nat.zero_le _)
  · exact c.weaken (by omega) (Nat.zero_le _)

theorem test (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hp : p ≤ 2*q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (W S T : Mask V) (s : ℕ) (B : Mask V) :
    ∃ N, Done q key d M N ∧ Test q key d W S T p s B M N := by
  obtain ⟨P,t⟩ := GateWitness.count hd hn hv hm hg B
  by_cases b : (d.card B).val = s
  · obtain ⟨N,n,r⟩ := witnesses hd hn hv hp t.words t.graph W S T B (4^p)
    exact ⟨N,⟨n.words,n.graph,t.stable.trans n.stable⟩,P,t,by rw [if_pos b]; exact r⟩
  · exact ⟨P,⟨t.words,t.graph,t.stable⟩,P,t,by rw [if_neg b]⟩

def allMeter (d : Indexed.Data V) (W S T : Mask V) (p s : ℕ) : List (Mask V) → Meter
  | [] => Meter.empty
  | B::L => (testMeter d W S T p s B).add (allMeter d W S T p s L)

theorem append (d : Indexed.Data V) (W S T : Mask V) (p s : ℕ) (L R : List (Mask V)) :
    allMeter d W S T p s (L++R) = (allMeter d W S T p s L).add (allMeter d W S T p s R) := by
  induction L with
  | nil => simp [allMeter,Meter.add,Meter.empty]
  | cons x L ih =>
    rw [List.cons_append,allMeter,ih,allMeter]
    simp only [Meter.add,Nat.add_assoc]

def choose (d : Indexed.Data V) (W S T : Mask V) (p s : ℕ) (z : ℕ × Mask V) (B : Mask V) :
    Code (ℕ × Mask V) := do
  let b ← d.test W S T p s B
  return if b then Indexed.Data.chooseStep z B else z

theorem enum_paid (hd : d.Valid) (W S T : Mask V) (p s : ℕ) (L : List V)
    (x : Mask V) (z : ℕ × Mask V) :
    Paid (allMeter d W S T p s (Indexed.Data.order L x))
      (d.enumSub (choose d W S T p s) L x z).time 0 := by
  induction L generalizing x z with
  | nil =>
    have h := test_paid hd W S T p s x
    simp only [Indexed.Data.order,allMeter,Indexed.Data.enumSub,choose,Code.time_bind,Code.time_pure]
    exact (h.add (Paid.empty 0)).weaken (by omega) le_rfl
  | cons v L ih =>
    rw [Indexed.Data.order,append,Indexed.Data.enumSub,Code.time_bind,Code.time_bind,hd.materialize]
    exact ((ih x z).add (ih (Indexed.cup (Indexed.single v) x)
      (d.enumSub (choose d W S T p s) L x z).val)).weaken (by omega) le_rfl

theorem paid (hd : d.Valid) (W S T : Mask V) (p s j : ℕ) :
    Paid (allMeter d W S T p s (d.seq T)) (d.select T (d.test W S T p s) j).time 0 := by
  change Paid _ ((do
    let r ← d.subsets T (choose d W S T p s) (j+1,zero)
    pure r.2 : Code (Mask V))).time 0
  rw [Code.time_bind,Indexed.Data.subsets,Code.time_bind,Indexed.Data.val_list]
  exact (enum_paid hd W S T p s (d.vs.filter T) zero (j+1,zero)).weaken (by omega) le_rfl

def Trace (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W S T : Mask V)
    (p s : ℕ) : List (Mask V) → Mem → Mem → Prop
  | [], M, N => N = M
  | B::L, M, N => ∃ P, Test q key d W S T p s B M P ∧ Trace q key d W S T p s L P N

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hp : p ≤ 2*q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (W S T : Mask V) (s : ℕ) (L : List (Mask V)) :
    ∃ N, Done q key d M N ∧ Trace q key d W S T p s L M N := by
  induction L generalizing M with
  | nil => exact ⟨M,⟨hm,hg,Stable.refl _ _⟩,rfl⟩
  | cons B L ih =>
    obtain ⟨P,t,r⟩ := test hd hn hv hp hm hg W S T s B
    obtain ⟨N,n,u⟩ := ih t.words t.graph
    exact ⟨N,⟨n.words,n.graph,t.stable.trans n.stable⟩,P,r,u⟩

/-- This is the accumulator whose second projection is published. -/
theorem select_eq (hd : d.Valid) (W S T : Mask V) (p s j : ℕ) :
    (d.select T (d.test W S T p s) j).val =
      ((d.seq T).foldl (fun z B => (choose d W S T p s z B).val) (j+1,zero)).2 := by
  simp only [Indexed.Data.select,Code.val_bind,Code.val_pure,hd.subsets,choose]

end DFVS.Flat.GateFilter
