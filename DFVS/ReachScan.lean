import DFVS.Reduction
import Mathlib.Data.Fintype.BigOperators

/-! Stack traversal with explicit seed, vertex and adjacency-entry counters.
The executable input consists of outgoing lists, initial vertices and a deletion
set. The charge is the number of scans, with membership and marks as primitives. -/

namespace DFVS.Scan
open Finset
variable {V : Type*} [DecidableEq V]

structure State (V : Type*) where
  seen : Finset V
  todo : List V

def done (s : State V) := s.seen \ s.todo.toFinset

def Valid (s : State V) :=
  s.todo.Nodup ∧ ∀ v ∈ s.todo, v ∈ s.seen

def offer (X : Finset V) (s : State V) (v : V) : State V :=
  if v ∉ X ∧ v ∉ s.seen then ⟨insert v s.seen, v :: s.todo⟩ else s

def push (X : Finset V) : List V → State V → State V × ℕ
  | [], s => (s, 0)
  | v :: vs, s =>
    let r := push X vs (offer X s v)
    (r.1, r.2 + 1)

variable {s : State V} {X : Finset V} {u v : V} {t : List V} {B : Finset V}

theorem offer_spec (hs : Valid s) (X : Finset V) (v : V) :
    Valid (offer X s v) ∧ done (offer X s v) = done s ∧
    ∀ w, w ∈ (offer X s v).seen ↔ w ∈ s.seen ∨ w = v ∧ w ∉ X := by
  unfold offer
  split
  · rename_i h
    have hn : v ∉ s.todo := fun hv => h.2 (hs.2 v hv)
    refine ⟨⟨List.nodup_cons.mpr ⟨hn,hs.1⟩, ?_⟩, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | h'
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (hs.2 w h')
    · ext w
      by_cases e : w = v
      · subst w
        simp [done,h.2]
      · simp [done,e]
    · intro w
      by_cases e : w = v
      · subst w
        simp [h.1]
      · simp [e]
  · rename_i h
    refine ⟨hs,rfl,fun w => ⟨Or.inl, ?_⟩⟩
    rintro (h'|⟨rfl,h'⟩)
    · exact h'
    · exact by_contra fun hn => h ⟨h',hn⟩

theorem push_spec (hs : Valid s) (X : Finset V) (t : List V) :
    Valid (push X t s).1 ∧ done (push X t s).1 = done s ∧
    (∀ w, w ∈ (push X t s).1.seen ↔ w ∈ s.seen ∨ w ∈ t ∧ w ∉ X) ∧
    (push X t s).2 = t.length := by
  induction t generalizing s with
  | nil => simp [push,hs]
  | cons u t ih =>
    obtain ⟨ho,hd,hm⟩ := offer_spec hs X u
    obtain ⟨ho',hd',hm',hc⟩ := ih ho
    refine ⟨ho',hd'.trans hd,?_,congrArg Nat.succ hc⟩
    intro w
    simp only [push,hm',hm,List.mem_cons]
    tauto

def edge (A : V → List V) (u v : V) := v ∈ A u

def step (A : V → List V) (X : Finset V) (u v : V) :=
  u ∉ X ∧ edge A u v ∧ v ∉ X

def reached (A : V → List V) (X : Finset V) (S : List V) (v : V) :=
  ∃ u ∈ S, u ∉ X ∧ Relation.ReflTransGen (step A X) u v

structure Inv (A : V → List V) (X : Finset V) (S : List V) (s : State V) : Prop where
  valid : Valid s
  seeds : ∀ u ∈ S, u ∉ X → u ∈ s.seen
  sound : ∀ u ∈ s.seen, reached A X S u
  closed : ∀ u ∈ done s, ∀ v ∈ A u, v ∉ X → v ∈ s.seen

variable {A : V → List V} {S : List V}

theorem initial (A : V → List V) (X : Finset V) (S : List V) :
    Inv A X S (push X S ⟨∅,[]⟩).1 ∧ done (push X S ⟨∅,[]⟩).1 = ∅ ∧
    (push X S ⟨∅,[]⟩).2 = S.length := by
  obtain ⟨hv,hd,hm,hc⟩ := push_spec (s := ⟨∅,[]⟩) (by simp [Valid]) X S
  have he : done (push X S ⟨∅,[]⟩).1 = ∅ := by rw [hd]; simp [done]
  refine ⟨⟨hv,fun u hu hx => (hm u).mpr (.inr ⟨hu,hx⟩),?_,?_⟩,he,hc⟩
  · intro u hu
    obtain ⟨hS,hX⟩ := (hm u).mp hu |>.resolve_left (notMem_empty u)
    exact ⟨u,hS,hX,.refl⟩
  · simp [he]

omit [DecidableEq V] in
theorem reached.outside (h : reached A X S v) : v ∉ X := by
  obtain ⟨u,_,hx,p⟩ := h
  cases p with
  | refl => exact hx
  | tail _ e => exact e.2.2

theorem advance (h : Inv A X S ⟨B,u::t⟩) :
    Inv A X S (push X (A u) ⟨B,t⟩).1 ∧
    done (push X (A u) ⟨B,t⟩).1 = insert u (done ⟨B,u::t⟩) ∧
    u ∉ done ⟨B,u::t⟩ ∧ (push X (A u) ⟨B,t⟩).2 = (A u).length := by
  have hu : u ∈ B := h.valid.2 u (List.mem_cons_self ..)
  obtain ⟨hnt,hnd⟩ := List.nodup_cons.mp h.valid.1
  have ok : Valid ⟨B,t⟩ :=
    ⟨hnd,fun v hv => h.valid.2 v (List.mem_cons_of_mem _ hv)⟩
  obtain ⟨hv,hd,hm,hc⟩ := push_spec ok X (A u)
  have he : done (push X (A u) ⟨B,t⟩).1 = insert u (done ⟨B,u::t⟩) := by
    rw [hd]
    ext w
    by_cases e : w = u
    · subst w
      simp [done,hu,hnt]
    · simp [done,e]
  refine ⟨⟨hv,?_,?_,?_⟩,he,by simp [done],hc⟩
  · exact fun w hw hx => (hm w).mpr (.inl (h.seeds w hw hx))
  · intro w hw
    rcases (hm w).mp hw with hw' | ⟨he',hx⟩
    · exact h.sound w hw'
    have hr := h.sound u hu
    have hx' := hr.outside
    obtain ⟨a,ha,hax,p⟩ := hr
    exact ⟨a,ha,hax,p.tail ⟨hx',he',hx⟩⟩
  · rw [he]
    intro w hw v hv' hx
    rcases mem_insert.mp hw with rfl | hw'
    · exact (hm v).mpr (.inr ⟨hv',hx⟩)
    · exact (hm v).mpr (.inl (h.closed w hw' v hv' hx))

theorem finish (h : Inv A X S ⟨B,[]⟩) (v : V) :
    v ∈ B ↔ reached A X S v := by
  refine ⟨h.sound v,?_⟩
  rintro ⟨u,hu,hx,p⟩
  induction p with
  | refl => exact h.seeds _ hu hx
  | tail p e ih => exact h.closed _ (by simpa [done] using ih) _ e.2.1 e.2.2

structure Result (V : Type*) where
  seen : Finset V
  order : List V
  scans : ℕ
  setup : ℕ

def visit (A : V → List V) (X : Finset V) : ℕ → State V → Result V
  | 0,s => ⟨s.seen,[],0,0⟩
  | _+1,⟨B,[]⟩ => ⟨B,[],0,0⟩
  | f+1,⟨B,u::t⟩ =>
    let z := push X (A u) ⟨B,t⟩
    let r := visit A X f z.1
    ⟨r.seen,u::r.order,1+z.2+r.scans,0⟩

structure Spec (A : V → List V) (X : Finset V) (S : List V)
    (D : Finset V) (r : Result V) : Prop where
  correct : ∀ v, v ∈ r.seen ↔ reached A X S v
  unique : r.order.Nodup
  fresh : ∀ v ∈ r.order, v ∉ D
  cover : r.seen = D ∪ r.order.toFinset
  cost : r.scans = ∑ u ∈ r.order.toFinset, (1 + (A u).length)

variable [Fintype V]

theorem visit_spec {fuel : ℕ} (h : Inv A X S s)
    (hf : Fintype.card V ≤ (done s).card + fuel) :
    Spec A X S (done s) (visit A X fuel s) := by
  induction fuel generalizing s with
  | zero =>
    rcases s with ⟨B,_|⟨u,t⟩⟩
    · exact ⟨finish h, by simp [visit], by simp [visit], by simp [visit,done], by simp [visit]⟩
    · obtain ⟨_,he,hn,_⟩ := advance h
      have hb := card_le_univ (insert u (done ⟨B,u::t⟩))
      rw [card_insert_of_notMem hn] at hb
      omega
  | succ f ih =>
    rcases s with ⟨B,_|⟨u,t⟩⟩
    · exact ⟨finish h, by simp [visit], by simp [visit], by simp [visit,done], by simp [visit]⟩
    obtain ⟨hi,he,hn,hc⟩ := advance h
    have hr := ih hi (by rw [he,card_insert_of_notMem hn]; omega)
    let r := visit A X f (push X (A u) ⟨B,t⟩).1
    have fresh : ∀ v ∈ r.order, v ∉ insert u (done ⟨B,u::t⟩) := he ▸ hr.fresh
    have hu : u ∉ r.order := fun hm => fresh u hm (mem_insert_self ..)
    refine ⟨hr.correct,List.nodup_cons.mpr ⟨hu,hr.unique⟩,?_,?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hn
      · exact fun e => fresh w hw' (mem_insert_of_mem e)
    · change r.seen = done ⟨B,u::t⟩ ∪ (u::r.order).toFinset
      have e : r.seen = insert u (done ⟨B,u::t⟩) ∪ r.order.toFinset := by
        rw [← he]; exact hr.cover
      rw [e,List.toFinset_cons,insert_union,union_insert]
    · change 1 + (push X (A u) ⟨B,t⟩).2 + r.scans =
        ∑ w ∈ (u::r.order).toFinset, (1 + (A w).length)
      rw [hc,List.toFinset_cons,sum_insert (by simpa using hu)]
      exact congrArg (_ + ·) hr.cost

def entries (A : V → List V) := ∑ u, (A u).length

theorem Spec.scans_le {D : Finset V} {r : Result V} (h : Spec A X S D r) :
    r.scans ≤ Fintype.card V + entries A := by
  rw [h.cost]
  apply le_trans (sum_le_sum_of_subset (subset_univ _))
  simp [sum_add_distrib,entries]

def run (A : V → List V) (X : Finset V) (S : List V) : Result V :=
  let z := push X S ⟨∅,[]⟩
  let r := visit A X (Fintype.card V) z.1
  {r with setup := z.2}

theorem run_spec (A : V → List V) (X : Finset V) (S : List V) :
    Spec A X S ∅ (run A X S) ∧ (run A X S).setup = S.length := by
  obtain ⟨hi,he,hc⟩ := initial A X S
  have hr := visit_spec (fuel := Fintype.card V) hi (by simp [he])
  rw [he] at hr
  exact ⟨⟨hr.correct,hr.unique,hr.fresh,hr.cover,hr.cost⟩,hc⟩

theorem run_scans (A : V → List V) (X : Finset V) (S : List V) :
    (run A X S).scans ≤ Fintype.card V + entries A :=
  (run_spec A X S).1.scans_le

theorem run_refl (A : V → List V) (S : List V) (v : V) :
    v ∈ (run A ∅ S).seen ↔ ∃ u ∈ S, Relation.ReflTransGen (edge A) u v := by
  have e : step A ∅ = edge A := by funext u v; simp [step]
  rw [(run_spec A ∅ S).1.correct]
  simp [reached,e]

theorem run_reach (A : V → List V) (X : Finset V) (S : List V) :
    (run A X S).seen = Reach (edge A) X S.toFinset := by
  ext v
  rw [(run_spec A X S).1.correct,mem_Reach]
  constructor
  · intro h
    refine ⟨h.outside,?_⟩
    obtain ⟨u,hu,_,p⟩ := h
    refine ⟨u,List.mem_toFinset.mpr hu,?_⟩
    rcases p.cases_head with e | ⟨w,hw,p'⟩
    · exact Or.inl e
    · exact Or.inr (Relation.TransGen.head' hw p')
  · rintro ⟨hx,u,hu,p⟩
    refine ⟨u,List.mem_toFinset.mp hu,?_⟩
    rcases p with rfl | p
    · exact ⟨hx,.refl⟩
    · exact ⟨p.left,p.to_reflTransGen⟩

/-- Fuse generation and insertion of the first successors, so the positive
search need not allocate a second copy of their adjacency lists. -/
def pushFirst (A : V → List V) (X : Finset V) : List V → State V → State V × ℕ
  | [], s => (s,0)
  | u::us,s =>
    let r := if u ∈ X then (s,0) else push X (A u) s
    let z := pushFirst A X us r.1
    (z.1,1 + r.2 + z.2)

def first (A : V → List V) (X : Finset V) (S : List V) :=
  (S.filter fun u => u ∉ X).flatMap A

omit [Fintype V] in
theorem push_append (X : Finset V) (l t : List V) (s : State V) :
    (push X (l ++ t) s).1 = (push X t (push X l s).1).1 := by
  induction l generalizing s with
  | nil => rfl
  | cons u l ih => exact ih (offer X s u)

omit [Fintype V] in
theorem pushFirst_spec (A : V → List V) (X : Finset V) (S : List V) (s : State V) :
    (pushFirst A X S s).1 = (push X (first A X S) s).1 := by
  induction S generalizing s with
  | nil => rfl
  | cons u t ih =>
    by_cases h : u ∈ X
    · simp [pushFirst,h,ih,first]
    · simp [pushFirst,h,ih,first,push_append]

omit [Fintype V] in
theorem pushFirst_cost (A : V → List V) (X : Finset V) (hs : Valid s) (h : S.Nodup) :
    (pushFirst A X S s).2 ≤ ∑ u ∈ S.toFinset, (1 + (A u).length) := by
  induction S generalizing s with
  | nil => simp [pushFirst]
  | cons u t ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,sum_insert (by simpa using hn)]
    by_cases he : u ∈ X
    · simp only [pushFirst,if_pos he]
      exact Nat.add_le_add (by omega) (ih hs ht)
    · obtain ⟨hv,_,_,hc⟩ := push_spec hs X (A u)
      simp only [pushFirst,if_neg he,hc]
      exact Nat.add_le_add_left (ih hv ht) _

def positive (A : V → List V) (X : Finset V) (S : List V) : Result V :=
  let z := pushFirst A X S ⟨∅,[]⟩
  let r := visit A X (Fintype.card V) z.1
  {r with setup := z.2}

theorem positive_spec (A : V → List V) (X : Finset V) (S : List V) :
    Spec A X (first A X S) ∅ (positive A X S) := by
  have hr := (run_spec A X (first A X S)).1
  unfold positive
  simp only [pushFirst_spec]
  exact ⟨hr.correct,hr.unique,hr.fresh,hr.cover,hr.cost⟩

omit [DecidableEq V] [Fintype V] in
theorem pos_head (h : Pos (edge A) X u v) :
    ∃ w, step A X u w ∧ Relation.ReflTransGen (step A X) w v := by
  induction h with
  | single e => exact ⟨_,e,.refl⟩
  | tail _ e ih =>
    obtain ⟨w,hw,hp⟩ := ih
    exact ⟨w,hw,hp.tail e⟩

theorem positive_front (A : V → List V) (C Z : Finset V) (L : List V) :
    (positive A (C ∪ Z) L).seen = front (edge A) C L.toFinset Z := by
  ext v
  rw [(positive_spec A _ _).correct,mem_front]
  simp only [reached,first,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,List.mem_toFinset]
  constructor
  · rintro ⟨w,⟨u,⟨hu,hx⟩,he⟩,hw,p⟩
    exact ⟨u,hu,Relation.TransGen.head' ⟨hx,he,hw⟩ p⟩
  · rintro ⟨u,hu,hp⟩
    obtain ⟨w,⟨hx,he,hw⟩,p⟩ := pos_head hp
    exact ⟨w,⟨u,⟨hu,hx⟩,he⟩,hw,p⟩

theorem positive_cost (A : V → List V) (X : Finset V) (h : S.Nodup) :
    (positive A X S).scans ≤ Fintype.card V + entries A ∧
    (positive A X S).setup ≤ Fintype.card V + entries A := by
  refine ⟨(positive_spec A X S).scans_le,?_⟩
  apply le_trans (pushFirst_cost A X (s := ⟨∅,[]⟩) (by simp [Valid]) h)
  apply le_trans (sum_le_sum_of_subset (subset_univ _))
  simp [sum_add_distrib,entries]

/-- Input representation of a simple digraph. The scan never enumerates vertex
pairs. This proposition just identifies lists with the abstract relation. -/
structure Represents (A : V → List V) (G : V → V → Prop) : Prop where
  exact_edge : edge A = G
  simple : ∀ u, (A u).Nodup

variable {G : V → V → Prop}

open scoped Classical

noncomputable def lists (G : V → V → Prop) (u : V) : List V :=
  (univ.filter (G u)).toList

omit [DecidableEq V] in
theorem lists_represents (G : V → V → Prop) : Represents (lists G) G := by
  refine ⟨?_, fun u => nodup_toList _⟩
  funext u v
  simp [edge,lists]

theorem Represents.entries_eq (h : Represents A G) :
    entries A = Compression.arcCount G := by
  unfold entries Compression.arcCount
  rw [card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  have he : (A u).toFinset = univ.filter (G u) := by
    ext v
    simp only [List.mem_toFinset,mem_filter,mem_univ,true_and]
    change edge A u v ↔ G u v
    rw [h.exact_edge]
  rw [← List.toFinset_card_of_nodup (h.simple u),he,card_filter]

theorem Represents.reach (h : Represents A G) (X S : Finset V) :
    (run A X S.toList).seen = Reach G X S ∧
    (run A X S.toList).scans ≤ Fintype.card V + Compression.arcCount G ∧
    (run A X S.toList).setup = S.card := by
  rw [run_reach,h.exact_edge,toList_toFinset,← h.entries_eq,(run_spec ..).2,length_toList]
  exact ⟨rfl,run_scans ..,rfl⟩

theorem Represents.refl (h : Represents A G) (S : List V) (v : V) :
    v ∈ (run A ∅ S).seen ↔ ∃ u ∈ S, Relation.ReflTransGen G u v := by
  rw [run_refl,h.exact_edge]

theorem Represents.front (h : Represents A G) (C L Z : Finset V) :
    (positive A (C ∪ Z) L.toList).seen = DFVS.front G C L Z ∧
    (positive A (C ∪ Z) L.toList).scans ≤ Fintype.card V + Compression.arcCount G ∧
    (positive A (C ∪ Z) L.toList).setup ≤ Fintype.card V + Compression.arcCount G := by
  rw [positive_front,h.exact_edge,toList_toFinset,← h.entries_eq]
  exact ⟨rfl,positive_cost A _ (nodup_toList _)⟩


/-- Build the outgoing lists with one table update for each arc supplied.
The table starts with a constant empty row at every index. -/
def build : List (V × V) → (V → List V) × ℕ
  | [] => (fun _ => [],0)
  | (u,v) :: es =>
    let r := build es
    (Function.update r.1 u (v :: r.1 u),r.2 + 1)

omit [Fintype V] in
theorem build_spec (es : List (V × V)) :
    (∀ u v, v ∈ (build es).1 u ↔ (u,v) ∈ es) ∧
    (build es).2 = es.length ∧
    (es.Nodup → ∀ u, ((build es).1 u).Nodup) := by
  induction es with
  | nil => simp [build]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨hm,hc,hn⟩ := ih
    refine ⟨?_,congrArg Nat.succ hc,?_⟩
    · intro u v
      by_cases h : u = a
      · subst u
        simp [build,hm]
      · simp [build,hm,h]
    · intro hd u
      obtain ⟨hf,ht⟩ := List.nodup_cons.mp hd
      by_cases h : u = a
      · subst u
        simp [build,hm,hf,hn ht]
      · simp [build,Function.update_of_ne h,hn ht]

omit [Fintype V] in
theorem build_represents (es : List (V × V)) (hn : es.Nodup)
    (he : ∀ u v, (u,v) ∈ es ↔ G u v) :
    Represents (build es).1 G ∧ (build es).2 = es.length := by
  obtain ⟨hm,hc,hs⟩ := build_spec es
  exact ⟨⟨funext fun u => funext fun v => propext ((hm u v).trans (he u v)),hs hn⟩,hc⟩

end DFVS.Scan
