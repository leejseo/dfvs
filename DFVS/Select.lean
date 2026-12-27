import DFVS.Chain
import DFVS.Pivot

/-!
# Selecting a median with residual SCCs

The ordering interface in Chain allows any reverse topological numbering.
A scan counts vertices at their entry rank and arcs at the later endpoint
rank. The two decoded sides at the crossing are the only sides needed.
-/
namespace DFVS.Recursive
open Finset Cut Cut.Net Median Flow.Network
open scoped Classical
noncomputable section
universe u
variable {q : Graph.{u}} {v : q.V} {B X : Finset q.V} {k μ : ℕ}

abbrev rootNet (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) :=
  network q.G (univ \ B) {v} ∅ {v} ∅ ∅ k

abbrev finalFlow (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) :=
  (rootNet q v B k).lastFlow k (fun _ => 0)

abbrev Order (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) :=
  (rootNet q v B k).Numbering (finalFlow q v B k)

def Order.layer (o : Order q v B k) (i : ℕ) := decode (o.side i)

theorem encoded (k : ℕ) (h : Optimal q.G (univ \ B) v μ X) :
    (rootNet q v B k).cut (encode q.G X) = μ := by
  have hq : Req q.G (univ \ B) {v} {v} ∅ ∅ X := ⟨h.1,empty_subset _,by simp⟩
  rw [rootNet,encode_cut hq,price_eq,h.2]
  simp

theorem decoded {Y : Finset (Node q.V)}
    (hy : (rootNet q v B k).Side Y) (hc : (rootNet q v B k).cut Y ≤ k) :
    Allowed q v B (decode Y) ∧ (boundary q.G (decode Y)).card ≤ (rootNet q v B k).cut Y := by
  have h := decode_le hy hc
  rw [price_eq] at h
  exact ⟨(decode_req hy hc).1,(Nat.le_add_right _ _).trans h⟩

structure Order.Optimality (o : Order q v B k) (μ : ℕ) : Prop where
  opt : ∀ i, Optimal q.G (univ \ B) v μ (o.layer i)
  extreme : ∀ X, Optimal q.G (univ \ B) v μ X →
    o.layer 0 ⊆ X ∧ X ⊆ o.layer (Fintype.card (Node q.V))
  adj : ∀ i X, Optimal q.G (univ \ B) v μ X →
    o.layer i ⊆ X → X ⊆ o.layer (i+1) → X = o.layer i ∨ X = o.layer (i+1)

theorem Order.ordered (o : Order q v B k) (i : ℕ) :
    o.layer i ⊆ o.layer (i+1) :=
  fun _ h => mem_decode.mpr (o.side_mono (Nat.le_succ i) (mem_decode.mp h))

theorem Order.optimality (o : Order q v B k) (hk : μ ≤ k)
    (hex : ∃ X, Optimal q.G (univ \ B) v μ X)
    (hmin : ∀ X, Allowed q v B X → μ ≤ (boundary q.G X).card) : o.Optimality μ := by
  let g := rootNet q v B k
  obtain ⟨M,hm⟩ := hex
  have hs : g.Side (encode q.G M) := encode_side
  have hc : g.cut (encode q.G M) = μ := encoded k hm
  obtain ⟨j,hf,hn⟩ := lastFlow_spec (zero_feasible g) k hs
    (hc.le.trans (hk.trans (Nat.le_add_left ..)))
  have hj := (hf.lower hs).trans hc.le
  have hi (i : ℕ) : g.cut (o.side i) = j := o.minimum hf hn i
  have hle (i : ℕ) := decoded (o.side_src hn i) ((hi i).le.trans (hj.trans hk))
  have hμ : μ = j := le_antisymm ((hmin _ (hle 0).1).trans
    ((hle 0).2.trans (hi 0).le)) hj
  refine ⟨fun i => ⟨(hle i).1,le_antisymm
    ((hle i).2.trans ((hi i).le.trans hμ.ge)) (hmin _ (hle i).1)⟩,?_,?_⟩
  · intro X hx
    have hx' : g.cut (encode q.G X) = j := (encoded k hx).trans hμ
    obtain ⟨hl,hr⟩ := o.extremes hf encode_side hx'
    exact ⟨fun _ h => mem_orig.mp (hl (mem_decode.mp h)),
      fun _ h => mem_decode.mpr (hr (mem_orig.mpr h))⟩
  intro i X hx hL hR
  by_cases h : X ⊆ o.layer i
  · exact .inl (Subset.antisymm h hL)
  obtain ⟨u,hu,hu'⟩ := not_subset.mp h
  right
  apply Subset.antisymm hR
  intro w hw
  by_contra hn'
  have huj := o.side_jump (mem_decode.mp (hR hu)) (fun h => hu' (mem_decode.mpr h))
  have hwj := o.side_jump (mem_decode.mp hw) (fun h => hn' (hL (mem_decode.mpr h)))
  have hx' : g.cut (encode q.G X) = j := (encoded k hx).trans hμ
  exact hn' (mem_orig.mp (minimum_closed hf encode_side hx' (mem_orig.mpr hu)
    (o.tied (huj.trans hwj.symm))))

def Order.entry (o : Order q v B k) (u : q.V) : ℕ :=
  let g := rootNet q v B k
  let f := finalFlow q v B k
  if orig u ∈ (Explore.traverse g f).1.seen then 0 else
  if orig u ∉ g.far f then Fintype.card (Node q.V)+1 else o.rank (orig u)+1

theorem Order.entry_spec (o : Order q v B k) {i : ℕ} (hi : i ≤ Fintype.card (Node q.V))
    (u : q.V) : o.entry u ≤ i ↔ u ∈ o.layer i := by
  rw [layer,mem_decode,Numbering.mem_side]
  simp only [entry, (Explore.traverse_spec (rootNet q v B k) (finalFlow q v B k)).2.1,
    mem_far,not_not]
  split
  · rename_i h
    simp [h]
  rename_i h
  split <;> rename_i h' <;> simp only [h,h',false_or,not_true_eq_false,and_false,not_false_eq_true,and_true]
  · exact iff_false_intro (not_lt_of_ge hi)
  · exact Iff.rfl

/-- Each vertex contributes one count. Each arc contributes one at the
later of the two ranks, including loops. -/
def Order.events (o : Order q v B k) : List ℕ :=
  (univ : Finset q.V).toList.map o.entry ++
  (edges q.G).toList.map (fun e => max (o.entry e.1) (o.entry e.2))

theorem Order.events_length (o : Order q v B k) : o.events.length = q.size := by
  simp only [events,List.length_append,List.length_map,length_toList,card_univ]
  rfl

private theorem count_filter {α : Type*} (s : Finset α) (a : α → ℕ) (i : ℕ) :
    List.countP (fun j => decide (j ≤ i)) (s.toList.map a) = (s.filter (fun u => a u ≤ i)).card := by
  classical
  rw [List.countP_map,List.countP_eq_length_filter,← List.toFinset_card_of_nodup
    (s.nodup_toList.filter _)]
  congr 1
  ext u
  simp

theorem Order.events_count (o : Order q v B k) {i : ℕ} (hi : i ≤ Fintype.card (Node q.V)) :
    o.events.countP (fun j => decide (j ≤ i)) = mass q (o.layer i) := by
  rw [events,List.countP_append,count_filter,count_filter,mass,Graph.size]
  apply congrArg₂ Nat.add
  · have he : univ.filter (fun u => o.entry u ≤ i) = o.layer i := by
      ext u
      simp only [mem_filter,mem_univ,true_and,o.entry_spec hi]
    rw [he]
    exact (Fintype.card_coe _).symm
  · symm
    unfold Compression.arcCount
    apply card_bij (fun e _ => (e.1.val,e.2.val))
    · intro e he
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,Nat.max_le.mpr
        ⟨(o.entry_spec hi _).mpr e.1.property,(o.entry_spec hi _).mpr e.2.property⟩⟩
    · intro x _ y _ he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
    · intro e he
      obtain ⟨hge,hc⟩ := mem_filter.mp he
      obtain ⟨ha,hb⟩ := Nat.max_le.mp hc
      exact ⟨(⟨e.1,(o.entry_spec hi _).mp ha⟩,⟨e.2,(o.entry_spec hi _).mp hb⟩),
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hge).2⟩,rfl⟩

/-- Histogram construction. One array increment per input event. -/
def histogram (m : ℕ) : List ℕ → Array ℕ
  | [] => Array.replicate m 0
  | i :: xs => (histogram m xs).modify i Nat.succ

theorem histogram_spec {m j : ℕ} (hj : j < m) (xs : List ℕ) :
    (histogram m xs)[j]? = some (xs.countP (fun i => decide (i = j))) := by
  induction xs with
  | nil => simp [histogram,hj]
  | cons i xs ih =>
    rw [histogram,Array.getElem?_modify,ih,List.countP_cons]
    by_cases h : i = j <;> simp [h]

def cumulative (a : Array ℕ) (m : ℕ) :=
  ∑ j ∈ range m, a[j]?.getD 0

theorem cumulative_spec (xs : List ℕ) {i m : ℕ} (hi : i < m) :
    cumulative (histogram m xs) (i+1) = xs.countP (fun j => decide (j ≤ i)) := by
  have h (j : ℕ) (hj : j ∈ range (i+1)) :=
    histogram_spec ((mem_range.mp hj).trans_le hi) xs
  unfold cumulative
  rw [sum_congr rfl (fun j hj => congrArg (fun x : Option ℕ => x.getD 0) (h j hj))]
  simp only [Option.getD_some]
  clear h
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.countP_cons,decide_eq_true_eq,sum_add_distrib,sum_ite_eq,mem_range]
    rw [ih]
    simp

/-- A running sum and the first strict crossing, scanning exactly m bins. -/
def scan (a : Array ℕ) (total : ℕ) : ℕ → Option ℕ × ℕ
  | 0 => (none,0)
  | i+1 =>
    let prev := scan a total i
    let next := prev.2 + a[i]?.getD 0
    (prev.1.or (if total < 2*next then some i else none),next)

theorem scan_spec (a : Array ℕ) (total m : ℕ) :
    (scan a total m).2 = cumulative a m ∧
    ((scan a total m).1 = none → 2*cumulative a m ≤ total) ∧
    (∀ i, (scan a total m).1 = some i →
      i < m ∧ 2*cumulative a i ≤ total ∧ total < 2*cumulative a (i+1)) := by
  induction m with
  | zero => simp [scan,cumulative]
  | succ m ih =>
    obtain ⟨hc,hn,hs⟩ := ih
    have he : cumulative a (m+1) = cumulative a m + a[m]?.getD 0 := sum_range_succ _ m
    simp only [scan,hc,← he,true_and]
    cases ho : (scan a total m).1 with
    | none =>
      by_cases hh : total < 2*cumulative a (m+1)
      · simp [hh,hn ho]
      · simp [hh,le_of_not_gt hh]
    | some j =>
      have hj := hs j ho
      simp [hj.1.le,hj.2]

/-- Membership via the same two tables used for the event times. -/
def Order.fromTables (o : Order q v B k) (i : ℕ) :=
  let g := rootNet q v B k
  let f := finalFlow q v B k
  let src := (Explore.traverse g f).1.seen
  let far := g.far f
  univ.filter fun u => orig u ∈ src ∨ (o.rank (orig u) < i ∧ orig u ∈ far)

theorem Order.fromTables_eq (o : Order q v B k) (i : ℕ) : o.fromTables i = o.layer i := by
  ext u
  simp only [fromTables,mem_filter,mem_univ,true_and,layer,mem_decode,Numbering.mem_side,
    (Explore.traverse_spec (rootNet q v B k) (finalFlow q v B k)).2.1,mem_far]

def Order.pick (o : Order q v B k) : Finset q.V × Finset q.V :=
  let n := Fintype.card (Node q.V)
  let a := histogram (n+1) o.events
  match (scan a (mass q univ) (n+1)).1 with
  | none => (o.fromTables n,univ)
  | some 0 => (∅,o.fromTables 0)
  | some (i+1) => (o.fromTables i,o.fromTables (i+1))

theorem Order.pick_spec (o : Order q v B k) (h : o.Optimality μ) :
    Junction q.G (univ \ B) v μ (mass q) o.pick.1 o.pick.2 := by
  let n := Fintype.card (Node q.V)
  let a := histogram (n+1) o.events
  let t := mass q univ
  have hcum (i) (hi : i ≤ n) : cumulative a (i+1) = mass q (o.layer i) :=
    (cumulative_spec (m := n+1) o.events (Nat.lt_succ_of_le hi)).trans (o.events_count hi)
  obtain ⟨_,hn,hs⟩ := scan_spec a t (n+1)
  simp only [pick,fromTables_eq]
  cases hres : (scan a t (n+1)).1 with
  | none =>
    have hlight := hn hres
    rw [hcum n le_rfl] at hlight
    exact ⟨subset_univ _,.inr ⟨h.opt _,hlight⟩,.inl rfl,
      fun X hx hl _ => .inl (Subset.antisymm (h.extreme X hx).2 hl)⟩
  | some j =>
    obtain ⟨hj,hlight,hheavy⟩ := hs _ hres
    rw [hcum j (Nat.le_of_lt_succ hj)] at hheavy
    cases j with
    | zero =>
      exact ⟨empty_subset _,.inl rfl,.inr ⟨h.opt _,hheavy⟩,
        fun X hx _ hr => .inr (Subset.antisymm hr (h.extreme X hx).1)⟩
    | succ i =>
      rw [hcum i ((Nat.le_succ i).trans (Nat.le_of_lt_succ hj))] at hlight
      exact ⟨o.ordered _,.inr ⟨h.opt _,hlight⟩,.inr ⟨h.opt _,hheavy⟩,h.adj i⟩

/-- Plug in any reverse topological residual SCC numbering. -/
abbrev Labeler := (q : Graph.{u}) → (v : q.V) → (B : Finset q.V) → (k : ℕ) → Order q v B k

def selectWith (label : Labeler.{u}) : Selector.{u} :=
  fun q v B k _ => (label q v B k).pick

theorem balancedWith (label : Labeler.{u}) : Balanced (selectWith label) := by
  intro q v B k μ _ hk hex hmin
  let o := label q v B k
  exact o.pick_spec (o.optimality hk hex hmin)

def residualSelect : Selector.{u} :=
  selectWith (fun q v B k => numbering (rootNet q v B k) (finalFlow q v B k))

theorem residualBalanced : Balanced residualSelect.{u} := balancedWith _

end
end DFVS.Recursive
