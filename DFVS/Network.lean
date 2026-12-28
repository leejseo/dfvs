import DFVS.Flow
import DFVS.MinCutTree
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Farthest-side queries as capacitated network cuts

A graph vertex v has an original node and a gate. An edge u→v forces the
gate of v onto the source side when u is there. The arc from a gate to its
vertex then charges exactly one unit for a boundary vertex. Forbidden
destinations, protected vertices, prescribed inclusions and exclusions all
use capacity p+1. Terminal charges use one further arc per terminal.

Each query has 2n+2 nodes and m+4n arc slots. Inactive slots are loops at
the source or sink, which contribute to no cut.
-/

namespace DFVS.Cut.Net
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : V → V → Prop} {W S T U I D A : Finset V} {p : ℕ}

abbrev Node (V : Type*) := Option (Option (V ⊕ V))

def source : Node V := none
def sink : Node V := some none
def orig (v : V) : Node V := some (some (.inl v))
def gate (v : V) : Node V := some (some (.inr v))

noncomputable def edges (G : V → V → Prop) :=
  univ.filter (fun a : V × V => G a.1 a.2)

abbrev Edge (G : V → V → Prop) := V ⊕ V ⊕ ↥(edges G) ⊕ V ⊕ V

def wire (G : V → V → Prop) (W S T U I D : Finset V) (p : ℕ) :
    Edge G → Node V × Node V × ℕ
  | .inl v => (source, if v ∈ S ∨ v ∈ I then orig v else source, p+1)
  | .inr (.inl v) => (if v ∈ U then gate v else sink, sink, p+1)
  | .inr (.inr (.inl e)) => (orig e.1.1, gate e.1.2, p+1)
  | .inr (.inr (.inr (.inl v))) => (gate v, orig v, if v ∈ W then p+1 else 1)
  | .inr (.inr (.inr (.inr v))) =>
      (if v ∈ D ∨ v ∈ T then orig v else sink, sink, if v ∈ D then p+1 else 1)

def network (G : V → V → Prop) (W S T U I D : Finset V) (p : ℕ) :
    Flow.Network (Node V) (Edge G) where
  src := source
  dst := sink
  tail e := (wire G W S T U I D p e).1
  head e := (wire G W S T U I D p e).2.1
  cap e := (wire G W S T U I D p e).2.2

omit [DecidableEq V] in
theorem node_count : Fintype.card (Node V) = 2 * Fintype.card V + 2 := by
  simp only [Node,Fintype.card_option,Fintype.card_sum]
  omega

omit [DecidableEq V] in
theorem edge_count : Fintype.card (Edge G) = (edges G).card + 4 * Fintype.card V := by
  simp only [Edge,Fintype.card_sum,Fintype.card_coe]
  omega

theorem capacities (e : Edge G) :
    (network G W S T U I D p).cap e = 1 ∨
    (network G W S T U I D p).cap e = p+1 := by
  rcases e with v | v | e | v | v <;> simp [network,wire] <;> tauto

noncomputable def encode (G : V → V → Prop) (A : Finset V) : Finset (Node V) :=
  univ.filter (fun x => match x with
    | none => True
    | some none => False
    | some (some (.inl v)) => v ∈ A
    | some (some (.inr v)) => ∃ u ∈ A, G u v)

omit [DecidableEq V] in
@[simp] theorem mem_source : source ∈ encode G A := by simp [source,encode]

omit [DecidableEq V] in
@[simp] theorem not_sink : sink ∉ encode G A := by simp [sink,encode]

omit [DecidableEq V] in
@[simp] theorem mem_orig {v : V} : orig v ∈ encode G A ↔ v ∈ A := by
  simp [orig,encode]

omit [DecidableEq V] in
@[simp] theorem mem_gate {v : V} : gate v ∈ encode G A ↔ ∃ u ∈ A, G u v := by
  simp [gate,encode]

def decode (B : Finset (Node V)) : Finset V :=
  univ.filter (fun v => orig v ∈ B)

@[simp] theorem mem_decode {B : Finset (Node V)} {v : V} : v ∈ decode B ↔ orig v ∈ B := by
  simp [decode]

@[simp] theorem decode_encode : decode (encode G A) = A := by
  ext v
  simp

theorem encode_side :
    (network G W S T U I D p).Side (encode G A) := ⟨mem_source,not_sink⟩

private def piece (G : V → V → Prop) (W S T U I D : Finset V) (p : ℕ)
    (B : Finset (Node V)) (e : Edge G) :=
  let g := network G W S T U I D p
  if g.tail e ∈ B ∧ g.head e ∉ B then g.cap e else 0

private theorem split_cut {B : Finset (Node V)} :
    (network G W S T U I D p).cut B =
    let f := piece G W S T U I D p B
    (∑ v, f (.inl v)) + ((∑ v, f (.inr (.inl v))) +
      ((∑ e, f (.inr (.inr (.inl e)))) +
        ((∑ v, f (.inr (.inr (.inr (.inl v))))) +
          (∑ v, f (.inr (.inr (.inr (.inr v)))))))) := by
  simp only [Flow.Network.cut, Fintype.sum_sum_type, piece]

theorem encode_cut (h : Req G W S U I D A) :
    (network G W S T U I D p).cut (encode G A) = price G T A := by
  let f := piece G W S T U I D p (encode G A)
  have he₁ (v : V) : f (.inl v) = 0 := by
    by_cases hv : v ∈ S ∨ v ∈ I
    · have ha := hv.elim (@h.1.1 v) (@h.2.1 v)
      simp [f,piece,network,wire,hv,ha]
    · simp [f,piece,network,wire,hv]
  have he₂ (v : V) : f (.inr (.inl v)) = 0 := by
    by_cases hv : v ∈ U
    · have hn : ¬ ∃ u ∈ A, G u v := fun ⟨u,hu,e⟩ => h.1.2.2 u hu v hv e
      simp [f,piece,network,wire,hv,hn]
    · simp [f,piece,network,wire,hv]
  have he₃ (e : ↥(edges G)) : f (.inr (.inr (.inl e))) = 0 := by
    have hg : G e.1.1 e.1.2 := (mem_filter.mp e.2).2
    have hstep : e.1.1 ∈ A → ∃ u ∈ A, G u e.1.2 := fun h => ⟨_,h,hg⟩
    by_cases ha : e.1.1 ∈ A
    · simp [f,piece,network,wire,hstep ha]
    · simp [f,piece,network,wire,ha]
  have he₄ (v : V) : f (.inr (.inr (.inr (.inl v)))) =
      if v ∈ boundary G A then 1 else 0 := by
    by_cases hv : v ∈ boundary G A
    · obtain ⟨hn,u,hu,hg⟩ := (mem_boundary G).mp hv
      have hw : v ∉ W := fun hw => hn (h.1.2.1 u hu v hw hg)
      have he : ∃ u ∈ A, G u v := ⟨u,hu,hg⟩
      simp [f,piece,network,wire,hv,hw,he,hn]
    · rw [if_neg hv]
      have hn : ¬ ((∃ u ∈ A, G u v) ∧ v ∉ A) := fun hh =>
        hv ((mem_boundary G).mpr ⟨hh.2,hh.1⟩)
      simp only [f,piece,network,wire,mem_gate,mem_orig,if_neg hn]
  have he₅ (v : V) : f (.inr (.inr (.inr (.inr v)))) =
      if v ∈ T ∩ A then 1 else 0 := by
    by_cases hv : v ∈ D
    · have hn : v ∉ A := disjoint_left.mp h.2.2 hv
      simp [f,piece,network,wire,hv,hn]
    · by_cases ht : v ∈ T <;> simp [f,piece,network,wire,hv,ht]
  rw [split_cut,price_eq]
  simp only [show piece G W S T U I D p (encode G A) = f from rfl,he₁,he₂,he₃,he₄,he₅,
    sum_const_zero,zero_add,sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter]

variable {B : Finset (Node V)}

private theorem forced (hb : (network G W S T U I D p).cut B ≤ p) (e : Edge G)
    (hcap : (network G W S T U I D p).cap e = p+1)
    (ht : (network G W S T U I D p).tail e ∈ B) :
    (network G W S T U I D p).head e ∈ B := by
  by_contra hn
  have he : piece G W S T U I D p B e ≤ p :=
    (single_le_sum (f := piece G W S T U I D p B) (fun _ _ => Nat.zero_le _)
      (mem_univ e)).trans hb
  simp only [piece,if_pos (And.intro ht hn),hcap] at he
  omega

private theorem force_gate (hb : (network G W S T U I D p).cut B ≤ p)
    {u v : V} (hu : u ∈ decode B) (hg : G u v) : gate v ∈ B := by
  let e : ↥(edges G) := ⟨(u,v),mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  exact forced hb (.inr (.inr (.inl e))) rfl (mem_decode.mp hu)

theorem decode_req (hs : (network G W S T U I D p).Side B)
    (hb : (network G W S T U I D p).cut B ≤ p) : Req G W S U I D (decode B) := by
  have force_source (v) (hv : v ∈ S ∨ v ∈ I) : v ∈ decode B := by
    apply mem_decode.mpr
    have h := forced hb (.inl v) rfl hs.1
    simpa only [network,wire,if_pos hv] using h
  refine ⟨⟨fun v hv => force_source v (.inl hv),?_,?_⟩,fun v hv => force_source v (.inr hv),?_⟩
  · intro u hu v hv hg
    exact mem_decode.mpr (forced hb (.inr (.inr (.inr (.inl v))))
      (by simp [network,wire,hv]) (force_gate hb hu hg))
  · intro u hu v hv hg
    exact hs.2 (forced hb (.inr (.inl v)) rfl
      (by simpa only [network,wire,if_pos hv] using force_gate hb hu hg))
  · apply disjoint_left.mpr
    intro v hv hv'
    exact hs.2 (forced hb (.inr (.inr (.inr (.inr v)))) (by simp [network,wire,hv])
      (by simpa [network,wire,hv] using mem_decode.mp hv'))

private theorem sum_indicator_le (A : Finset V) {f : V → ℕ}
    (h : ∀ v ∈ A, 1 ≤ f v) : A.card ≤ ∑ v, f v := by
  have he : A.card = ∑ v, if v ∈ A then 1 else 0 := by
    simp
  rw [he]
  apply sum_le_sum
  intro v _
  split
  · exact h v ‹_›
  · exact Nat.zero_le _

theorem decode_le (hs : (network G W S T U I D p).Side B)
    (hb : (network G W S T U I D p).cut B ≤ p) :
    price G T (decode B) ≤ (network G W S T U I D p).cut B := by
  rw [price_eq,split_cut]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply Nat.add_le_add
  · apply sum_indicator_le
    intro v hv
    obtain ⟨hn,u,hu,hg⟩ := (mem_boundary G).mp hv
    have hv' : orig v ∉ B := fun h => hn (mem_decode.mpr h)
    simp [piece,network,wire,force_gate hb hu hg,hv']
    split <;> omega
  · apply sum_indicator_le
    intro v hv
    obtain ⟨ht,hv⟩ := mem_inter.mp hv
    have hn : sink ∉ B := hs.2
    simp [piece,network,wire,mem_decode.mp hv,ht,hn]
    split <;> omega

/-- Evaluate a constrained vertex-cut query using bounded integral flow. -/
noncomputable def flowQuery (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :
    Query V := fun I D => ((network G W S T U I D p).query p).map decode

/-- Projection preserves the farthest optimum, including the no-solution
answer. In particular any valid augmenting paths give the same response. -/
theorem flowQuery_eq : flowQuery G W S T U p = farQuery G W S T U p := by
  funext I D
  let g := network G W S T U I D p
  have hq := g.query_spec p (by simp [g,network,source,sink])
  have hfar := farQuery_spec (G := G) (W := W) (S := S) (T := T) (U := U) (p := p) I D
  change (g.query p).map decode = _
  cases hres : g.query p with
  | none =>
    cases hA : farQuery G W S T U p I D with
    | none => rfl
    | some A =>
      obtain ⟨ha,hp,-⟩ := hfar.2 A hA
      exact False.elim (hq.1 hres (encode G A) encode_side ((encode_cut ha).le.trans hp))
  | some B =>
    obtain ⟨hs,hb,hm,hmax⟩ := hq.2 B hres
    have hreq := decode_req hs hb
    have hle := decode_le hs hb
    cases hA : farQuery G W S T U p I D with
    | none => exact False.elim (hfar.1 hA (decode B) hreq (hle.trans hb))
    | some A =>
      obtain ⟨ha,_,haMin,haMax⟩ := hfar.2 A hA
      have he : g.cut (encode G A) = price G T A := encode_cut ha
      have hcost := (haMin _ hreq).trans hle
      have hsub : encode G A ⊆ B := hmax _ encode_side (he.le.trans hcost)
      have hab : A ⊆ decode B := fun v hv => mem_decode.mpr (hsub (mem_orig.mpr hv))
      have hba : decode B ⊆ A := by
        by_contra hn
        exact (haMax _ hreq ⟨hab,hn⟩).not_ge (hle.trans ((hm _ encode_side).trans he.le))
      exact congrArg some (Subset.antisymm hba hab)

theorem flowQuery_spec : QuerySpec G W S T U p (flowQuery G W S T U p) := by
  rw [flowQuery_eq]
  exact farQuery_spec

/-- The family used throughout enumeration is identical to the one computed
by the binary recursion with flow queries. -/
theorem search_eq :
    search (flowQuery G W S T U p) (boundary G) firstVertex (2*p) ∅ ∅ =
      smallSides G W S T U p := by
  rw [flowQuery_eq]
  rfl

/-- Count the residual path searches in the same traversal as search,
including the final residual test at every minimum-cut query. -/
noncomputable def pathSearches (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :
    ℕ → Finset V → Finset V → ℕ
  | 0, I, D => (network G W S T U I D p).calls p
  | m+1, I, D =>
    let n := (network G W S T U I D p).calls p
    match flowQuery G W S T U p I D with
    | none => n
    | some A =>
      match firstVertex (boundary G A \ D) with
      | none => n
      | some v => n + pathSearches G W S T U p m (insert v A) D +
          pathSearches G W S T U p m A (insert v D)

theorem pathSearches_le (m : ℕ) :
    pathSearches G W S T U p m I D ≤
      (search (flowQuery G W S T U p) (boundary G) firstVertex m I D).calls * (p+1) := by
  induction m generalizing I D with
  | zero =>
    have hc := (network G W S T U I D p).calls_le p
    cases hq : flowQuery G W S T U p I D <;> simp [pathSearches,search,hq,hc]
  | succ m ih =>
    have hc := (network G W S T U I D p).calls_le p
    cases hq : flowQuery G W S T U p I D with
    | none => simp [pathSearches,search,hq,hc]
    | some A =>
      cases hv : firstVertex (boundary G A \ D) with
      | none => simp [pathSearches,search,hq,hv,hc]
      | some v =>
        simp only [pathSearches,search,hq,hv,Nat.add_mul,one_mul]
        exact Nat.add_le_add (Nat.add_le_add hc ih) ih

theorem pathSearches_bound :
    pathSearches G W S T U p (2*p) ∅ ∅ ≤ (2*4^p - 1) * (p+1) := by
  refine (pathSearches_le _).trans ?_
  rw [search_eq]
  exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt smallSides_spec.2.1)

end DFVS.Cut.Net

namespace DFVS.Cut.Net
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A single capped run supplies both the decoded answer and the number
of augmenting-path tests for this node. -/
private noncomputable def countedQuery (G : V → V → Prop) (W S T U : Finset V) (p : ℕ)
    (I D : Finset V) : Option (Finset V) × ℕ :=
  let g := network G W S T U I D p
  let r := g.cappedWith (Flow.Network.Explore.rows g).1 p (fun _ => 0)
  ((r.final.map g.farWithRows).map decode, r.tests)

private theorem countedQuery_eq (G : V → V → Prop) (W S T U : Finset V) (p : ℕ)
    (I D : Finset V) :
    countedQuery G W S T U p I D =
      (flowQuery G W S T U p I D, (network G W S T U I D p).calls p) := by
  simp only [countedQuery,Flow.Network.cappedWith_eq,Flow.Network.farWithRows_eq]
  rfl

/-- Traverse the cut tree once. Each child returns its family and query
count together with the total number of augmenting-path tests in its subtree. -/
noncomputable def countedSearch (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :
    ℕ → Finset V → Finset V → SearchResult V × ℕ
  | 0, I, D =>
    let q := countedQuery G W S T U p I D
    match q.1 with
    | none => (⟨∅, 1⟩, q.2)
    | some A => (⟨{A}, 1⟩, q.2)
  | m+1, I, D =>
    let q := countedQuery G W S T U p I D
    match q.1 with
    | none => (⟨∅, 1⟩, q.2)
    | some A =>
      match firstVertex (boundary G A \ D) with
      | none => (⟨{A}, 1⟩, q.2)
      | some v =>
        let l := countedSearch G W S T U p m (insert v A) D
        let r := countedSearch G W S T U p m A (insert v D)
        (⟨l.1.family ∪ r.1.family, 1 + l.1.calls + r.1.calls⟩, q.2 + l.2 + r.2)

theorem countedSearch_eq (G : V → V → Prop) (W S T U : Finset V) (p m : ℕ)
    (I D : Finset V) :
    countedSearch G W S T U p m I D =
      (search (flowQuery G W S T U p) (boundary G) firstVertex m I D,
        pathSearches G W S T U p m I D) := by
  induction m generalizing I D with
  | zero =>
    cases hq : flowQuery G W S T U p I D <;>
      simp only [countedSearch, countedQuery_eq, search, pathSearches, hq]
  | succ m ih =>
    cases hq : flowQuery G W S T U p I D with
    | none => simp only [countedSearch, countedQuery_eq, search, pathSearches, hq]
    | some A =>
      cases hv : firstVertex (boundary G A \ D) <;>
        simp only [countedSearch, countedQuery_eq, search, pathSearches, hq, hv, ih]

end DFVS.Cut.Net
