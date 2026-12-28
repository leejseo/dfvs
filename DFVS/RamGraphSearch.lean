import DFVS.RamNetBase
import DFVS.RamScc
import DFVS.RamFlow

/-!
# Walks in an indexed graph

Use the same address lists as for a cut, but only two kinds of wire have
positive capacity. They go from the source to the surviving seeds and
between surviving endpoints of input arcs. Thus reachability and cycle
detection use the search and SCC programs directly, at zero flow.
-/
namespace DFVS.Indexed.Data
open Finset Cut Net Flow Relation
variable {V : Type} [Fintype V] (d : Data V) (S X : Mask V)

def walkWire : Edge d.rel → Node V × Node V × ℕ
  | .inl v => (source, orig v, if S v && !X v then 1 else 0)
  | .inr (.inr (.inl a)) =>
    (orig a.1.1,orig a.1.2,if X a.1.1 || X a.1.2 then 0 else 1)
  | _ => (sink,sink,0)

def walkNet : Network (Node V) (Edge d.rel) :=
  ⟨source,sink,fun e => (d.walkWire S X e).1,
    fun e => (d.walkWire S X e).2.1,fun e => (d.walkWire S X e).2.2⟩

def live (u v : V) := u ∉ read X ∧ d.rel u v ∧ v ∉ read X

private theorem step_arc {u v : V} (h : d.live X u v) :
    (d.walkNet S X).Arc (fun _ => 0) (orig u) (orig v) := by
  classical
  let a : ↥(edges d.rel) := ⟨(u,v),mem_filter.mpr ⟨mem_univ _,h.2.1⟩⟩
  have hu : X u = false := by simpa using h.1
  have hv : X v = false := by simpa using h.2.2
  exact ⟨.inr (.inr (.inl a)),Or.inl ⟨rfl,rfl,by simp [walkNet,walkWire,a,hu,hv]⟩⟩

private theorem arc_cases {a b : Node V} (h : (d.walkNet S X).Arc (fun _ => 0) a b) :
    (a = source ∧ ∃ v ∈ read S, v ∉ read X ∧ b = orig v) ∨
    (∃ u v, d.live X u v ∧ a = orig u ∧ b = orig v) := by
  classical
  obtain ⟨e,⟨rfl,rfl,h⟩|⟨_,_,h⟩⟩ := h
  · rcases e with v|v|e|v|v <;> simp only [walkNet,walkWire] at h ⊢
    · split at h
      · rename_i hy
        simp at hy
        exact .inl ⟨trivial,v,(mem_read _ _).mpr hy.1,by simp [hy.2],rfl⟩
      · omega
    · omega
    · have he := (mem_filter.mp e.property).2
      split at h
      · omega
      · rename_i hy
        simp at hy
        exact .inr ⟨_,_,⟨by simp [hy.1],he,by simp [hy.2]⟩,rfl,rfl⟩
    · omega
    · omega
  · exact (Nat.lt_irrefl 0 h).elim

private theorem walk_orig {u : V} {b : Node V}
    (h : (d.walkNet S X).Can (fun _ => 0) (orig u) b) :
    ∃ v, b = orig v ∧ ReflTransGen (d.live X) u v := by
  induction h with
  | refl => exact ⟨_,rfl,.refl⟩
  | tail _ e ih =>
    obtain ⟨w,rfl,p⟩ := ih
    rcases d.arc_cases S X e with ⟨h,_⟩ | ⟨a,v,h,he,rfl⟩
    · cases h
    · cases he
      exact ⟨_,rfl,p.tail h⟩

private theorem walk_src {b : Node V}
    (h : (d.walkNet S X).Can (fun _ => 0) source b) :
    b = source ∨ ∃ v ∈ Reach d.rel (read X) (read S), b = orig v := by
  induction h with
  | refl => exact .inl rfl
  | tail _ e ih =>
    right
    rcases d.arc_cases S X e with ⟨_,v,hv,hx,rfl⟩ | ⟨a,v,h,rfl,rfl⟩
    · exact ⟨_,mem_Reach.mpr ⟨hx,v,hv,.inl rfl⟩,rfl⟩
    · rcases ih with he|⟨w,hw,he⟩
      · cases he
      cases he
      exact ⟨v,reach_step hw h.2.2 h.2.1,rfl⟩

theorem walk_iff (v : V) :
    (d.walkNet S X).Can (fun _ => 0) source (orig v) ↔ v ∈ Reach d.rel (read X) (read S) := by
  constructor
  · intro h
    rcases d.walk_src S X h with he|⟨w,hw,he⟩
    · cases he
    cases he
    exact hw
  · intro h
    obtain ⟨hx,u,hu,hp⟩ := mem_Reach.mp h
    have hs : u ∉ read X := hp.elim (fun he => he.symm ▸ hx) Pos.left
    have h1 : (d.walkNet S X).Can (fun _ => 0) source (orig u) := by
      simp only [mem_read,Bool.not_eq_true] at hs hu
      exact .single ⟨.inl u,Or.inl ⟨rfl,rfl,by simp [walkNet,walkWire,hs,hu]⟩⟩
    rcases hp with rfl|hp
    · exact h1
    clear hx h
    induction hp with
    | single e => exact h1.tail (d.step_arc S X e)
    | tail _ e ih => exact ih.tail (d.step_arc S X e)


variable [DecidableEq V]

/-- With no augmentations the residual walk program just marks vertices. -/
def reach : Code (Mask V) := do
  let vs ← d.nodes
  let es ← d.wires
  let n ← Code.size vs
  let m ← Code.size es
  let t ← Code.clock (RamFlow.step (d.walkNet S X) vs es (fun _ => 0))
    (RamFlow.deadline n m 0) (RamFlow.initial vs 0 RamFlow.blank)
  d.materialize (fun u => (t.2.2.parent (orig u)).isSome)

def labels (g : Network (Node V) (Edge d.rel)) (f : Edge d.rel → ℕ) :
    Code (Node V → ℕ) := do
  let vs ← d.nodes
  let es ← d.wires
  let n ← Code.size vs
  let m ← Code.size es
  RamScc.program g f vs es n m

def internalEdge (X : Mask V) (r : Node V → ℕ) (e : V × V) :=
  !(X e.1 || X e.2) && decide (r (orig e.1) = r (orig e.2))

def pivot (X : Mask V) : Code (Option V) := do
  let r ← d.labels (d.walkNet zero X) (fun _ => 0)
  Code.back (fun e v => if internalEdge X r e then some e.1 else v) none d.es

theorem time_reach : (d.reach S X).time ≤ 128*d.vol := by
  have hv := d.nodes_time
  have he := d.wires_time
  simp only [reach,Code.time_bind,Code.time_clock,time_materialize,Code.time_size,Code.val_size,
    RamFlow.deadline,nodes_length,wires_length]
  unfold vol at *
  omega

theorem time_labels (g : Network (Node V) (Edge d.rel)) (f : Edge d.rel → ℕ) :
    (d.labels g f).time ≤ 128*d.vol := by
  have hv := d.nodes_time
  have he := d.wires_time
  simp only [labels,Code.time_bind,RamScc.program,RamScc.time_programFrom,Code.time_size,Code.val_size,
    nodes_length,wires_length]
  unfold vol at *
  omega

theorem time_pivot : (d.pivot X).time ≤ 132*d.vol := by
  have h := d.time_labels (d.walkNet zero X) (fun _ => 0)
  simp only [pivot,Code.time_bind,Code.time_back]
  unfold vol at *
  omega

variable {d}
theorem Valid.reach (h : d.Valid) (S X : Mask V) :
    read (d.reach S X).val = Reach d.rel (read X) (read S) := by
  ext v
  simp only [Data.reach,Code.val_bind,Code.val_clock,Code.val_size,h.materialize,mem_read]
  exact (RamFlow.reach_spec (d.walkNet S X) h.nodes_enum h.wires_enum
    (fun _ => 0) (orig v)).trans (d.walk_iff S X v)

theorem Valid.labels (h : d.Valid) (g : Network (Node V) (Edge d.rel)) (f : Edge d.rel → ℕ) :
    ∃ r : g.Numbering f, (d.labels g f).val = r.rank := by
  simp only [Data.labels,Code.val_bind,Code.val_size]
  exact ⟨_,(RamScc.program_spec g f h.nodes_enum.length h.wires_enum.length
    h.nodes_enum h.wires_enum).1⟩


omit [DecidableEq V] [Fintype V] in
private theorem pivot_fold (r : Node V → ℕ) (L : List (V × V)) :
    L.foldr (fun e v => if internalEdge X r e then some e.1 else v) none =
      (L.find? (internalEdge X r)).map Prod.fst := by
  induction L with
  | nil => rfl
  | cons a l ih => cases he : internalEdge X r a <;> simp [he,ih]

omit [DecidableEq V] in
private theorem forward {u v : V} (h : Pos d.rel (read X) u v) :
    (d.walkNet zero X).Can (fun _ => 0) (orig u) (orig v) := by
  induction h with
  | single e => exact .single (d.step_arc zero X e)
  | tail _ e ih => exact ih.tail (d.step_arc zero X e)

omit [DecidableEq V] in
private theorem closed {u v : V} (h : d.live X u v)
    (p : ReflTransGen (d.live X) v u) : Pos d.rel (read X) u u := by
  have go {w} (p : ReflTransGen (d.live X) v w) : Pos d.rel (read X) u w := by
    induction p with
    | refl => exact .single h
    | tail _ e ih => exact ih.tail e
  exact go p

theorem Valid.pivot (h : d.Valid) (X : Mask V) :
    ((d.pivot X).val = none ↔ FVS d.rel (read X)) ∧
    ∀ v, (d.pivot X).val = some v → Pos d.rel (read X) v v := by
  obtain ⟨r,hr⟩ := h.labels (d.walkNet zero X) (fun _ => 0)
  simp only [Data.pivot,Code.val_bind,hr,Code.val_back,pivot_fold]
  let f := internalEdge X r.rank
  have sound (u : V) (he : (d.es.find? f).map Prod.fst = some u) :
      Pos d.rel (read X) u u := by
    obtain ⟨⟨v,w⟩,ha,rfl⟩ := Option.map_eq_some_iff.mp he
    have he := List.find?_some ha
    simp only [f,internalEdge,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,
      decide_eq_true_eq] at he
    obtain ⟨a,hv,hp⟩ := d.walk_orig zero X (r.tied he.2.symm)
    cases hv
    exact closed X ⟨by simp [he.1.1],List.mem_of_find?_eq_some ha,by simp [he.1.2]⟩ hp
  refine ⟨⟨?_,?_⟩,sound⟩
  · intro e v p
    have no (u : V) (ha : d.live X u v)
        (hb : (d.walkNet zero X).Can (fun _ => 0) (orig v) (orig u)) : False := by
      apply List.find?_eq_none.mp (Option.map_eq_none_iff.mp e) (u,v) ha.2.1
      have h1 : X u = false := by simpa using ha.1
      have h2 : X v = false := by simpa using ha.2.2
      have ht := le_antisymm (r.anti hb) (r.anti (.single (d.step_arc zero X ha)))
      simp [internalEdge,h1,h2,ht]
    cases p with
    | single h => exact no v h .refl
    | tail q h => exact no _ h (forward X q)
  · intro yes
    cases he : (d.es.find? f).map Prod.fst with
    | none => rfl
    | some u => exact (yes u (sound _ he)).elim

end DFVS.Indexed.Data
