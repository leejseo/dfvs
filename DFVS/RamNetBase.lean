import DFVS.RamData
import DFVS.Network

/-!
# Indexed lists for the split network

We emit two nodes and four extra wire addresses per vertex, together with
one wire address per input arc. The dependent membership evidence for an
arc erases. The traversals below operate directly on the supplied linked
lists, including the traversal that constructs the arc subtypes.
-/
namespace DFVS.Indexed.Data
open Cut Net Finset
variable {V : Type} (d : Data V)

def nodes : Code (List (Node V)) :=
  Code.back (fun v r => orig v :: gate v :: r) [source,sink] d.vs

theorem nodes_time : d.nodes.time ≤ 8*d.vol := by
  simp only [nodes,Code.time_back,vol]
  omega

theorem nodes_length : d.nodes.val.length = 2*d.vs.length + 2 := by
  rw [nodes,Code.val_back]
  induction d.vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldr_cons,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

private theorem mem_nodes (v : V) :
    orig v ∈ d.nodes.val ∧ gate v ∈ d.nodes.val ↔ v ∈ d.vs := by
  rw [nodes,Code.val_back]
  induction d.vs with
  | nil => simp [orig,gate,source,sink]
  | cons u vs ih =>
    by_cases h : v = u
    · subst u; simp
    simp only [List.foldr_cons,List.mem_cons]
    simp [orig,gate,h] at ih ⊢
    exact ih

private theorem nodup_all {α : Type} [Fintype α] (L : List α)
    (hl : L.length = Fintype.card α) (ha : ∀ v, v ∈ L) : RamFlow.Enum L := by
  classical
  have he : L.toFinset = univ := by ext v; simp [ha v]
  have hc : L.toFinset.card = L.length := by rw [he,hl,card_univ]
  exact ⟨(Multiset.toFinset_card_eq_card_iff_nodup (m := (L : Multiset α))).mp hc,ha⟩

variable [Fintype V]

theorem Valid.nodes_enum {d : Data V} (h : d.Valid) : RamFlow.Enum d.nodes.val := by
  refine nodup_all _ (by rw [nodes_length,node_count,h.verts.length]) ?_
  rintro (_|(_|v|v))
  · change source ∈ _
    rw [nodes,Code.val_back]
    induction d.vs <;> simp_all
  · change sink ∈ _
    rw [nodes,Code.val_back]
    induction d.vs <;> simp_all
  · exact ((d.mem_nodes v).mpr (h.verts.all v)).1
  · exact ((d.mem_nodes v).mpr (h.verts.all v)).2

private def arcWire (a : V × V) (h : a ∈ d.es) : Edge d.rel :=
  .inr (.inr (.inl ⟨a,by classical exact mem_filter.mpr ⟨mem_univ _,h⟩⟩))

private def arcWires : (L : List (V × V)) → (∀ ⦃x⦄, x ∈ L → x ∈ d.es) → Code (List (Edge d.rel))
  | [], _ => pure []
  | a :: L, h => do
    let r ← arcWires L (fun _ hm => h (List.mem_cons_of_mem _ hm))
    return d.arcWire a (h (List.mem_cons_self ..)) :: r

private theorem arcs_time (L : List (V × V)) (h : (∀ ⦃x⦄, x ∈ L → x ∈ d.es)) :
    (d.arcWires L h).time = 2*L.length + 1 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [arcWires,Code.time_bind,Code.time_pure,List.length_cons]
    rw [ih]
    omega

private theorem arcs_length (L : List (V × V)) (h : (∀ ⦃x⦄, x ∈ L → x ∈ d.es)) :
    (d.arcWires L h).val.length = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [arcWires,Code.val_bind,Code.val_pure,List.length_cons]
    rw [ih]

private theorem arc_mem (L : List (V × V)) (h : (∀ ⦃x⦄, x ∈ L → x ∈ d.es)) (a : V × V) (ha : a ∈ L) :
    d.arcWire a (h ha) ∈ (d.arcWires L h).val := by
  induction L with
  | nil => contradiction
  | cons e L ih =>
    simp only [arcWires,Code.val_bind,Code.val_pure,List.mem_cons]
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Or.inl rfl
    exact Or.inr (ih _ ha)

private def vertexWires (v : V) (r : List (Edge d.rel)) : List (Edge d.rel) :=
  .inl v :: .inr (.inl v) :: .inr (.inr (.inr (.inl v))) ::
    .inr (.inr (.inr (.inr v))) :: r

def wires : Code (List (Edge d.rel)) := do
  let arcs ← d.arcWires d.es (fun _ h => h)
  Code.back d.vertexWires arcs d.vs

theorem wires_time : d.wires.time ≤ 16*d.vol := by
  simp only [wires,Code.time_bind,Code.time_back,vol]
  rw [arcs_time]
  omega

theorem wires_length : d.wires.val.length = d.es.length + 4*d.vs.length := by
  have h (L : List V) (r : List (Edge d.rel)) :
      (L.foldr d.vertexWires r).length = r.length + 4*L.length := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.foldr_cons,vertexWires]
      simp only [List.length_cons,ih]
      omega
  simp only [wires,Code.val_bind,Code.val_back,h]
  rw [arcs_length]

private theorem move_disj {a b c d e f : Prop} :
    (a ∨ b ∨ c ∨ d ∨ e ∨ f) ↔ (e ∨ (a ∨ b ∨ c ∨ d) ∨ f) := by
  tauto

private theorem wires_mem (r : List (Edge d.rel)) (L : List V) (e : Edge d.rel) :
    e ∈ L.foldr d.vertexWires r ↔ e ∈ r ∨ ∃ v ∈ L, e ∈ d.vertexWires v [] := by
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [List.foldr_cons,vertexWires]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    simp only [List.mem_cons,ih,vertexWires,List.not_mem_nil,or_false]
    exact move_disj

theorem Valid.wires_enum {d : Data V} (h : d.Valid) : RamFlow.Enum d.wires.val := by
  classical
  refine nodup_all _ ?_ ?_
  · rw [wires_length,h.verts.length,h.count,edge_count]
    rfl
  intro e
  simp only [wires,Code.val_bind,Code.val_back,wires_mem]
  rcases e with v | v | e | v | v
  · exact Or.inr ⟨v,h.verts.all _,by simp [vertexWires]⟩
  · exact Or.inr ⟨v,h.verts.all _,by simp [vertexWires]⟩
  · exact Or.inl (d.arc_mem d.es _ e.val (mem_filter.mp e.property).2)
  · exact Or.inr ⟨v,h.verts.all _,by simp [vertexWires]⟩
  · exact Or.inr ⟨v,h.verts.all _,by simp [vertexWires]⟩

/-- All queries of the same graph use the same addresses. Only data in
the bit tables and the budget register affect the wire values. -/
def wireAt (W S T U : Mask V) (p : ℕ) (I D : Mask V) :
    Edge d.rel → Node V × Node V × ℕ
  | .inl v => (source, if S v || I v then orig v else source, p+1)
  | .inr (.inl v) => (if U v then gate v else sink, sink, p+1)
  | .inr (.inr (.inl e)) => (orig e.val.1, gate e.val.2, p+1)
  | .inr (.inr (.inr (.inl v))) => (gate v, orig v, if W v then p+1 else 1)
  | .inr (.inr (.inr (.inr v))) =>
      (if D v || T v then orig v else sink, sink, if D v then p+1 else 1)

def net (W S T U : Mask V) (p : ℕ) (I D : Mask V) :
    Flow.Network (Node V) (Edge d.rel) where
  src := source
  dst := sink
  tail e := (d.wireAt W S T U p I D e).1
  head e := (d.wireAt W S T U p I D e).2.1
  cap e := (d.wireAt W S T U p I D e).2.2

theorem net_eq [DecidableEq V] (W S T U : Mask V) (p : ℕ) (I D : Mask V) :
    d.net W S T U p I D =
    network d.rel (read W) (read S) (read T) (read U) (read I) (read D) p := by
  have he : d.wireAt W S T U p I D =
      wire d.rel (read W) (read S) (read T) (read U) (read I) (read D) p := by
    funext e
    rcases e with v | v | e | v | v <;> simp [wireAt,wire]
  unfold net
  rw [he]
  rfl

abbrev Tables := (Edge d.rel → ℕ) × Mask (Node V) × Mask (Node V)

structure TablesSpec [DecidableEq V] {d : Data V}
    (g : Flow.Network (Node V) (Edge d.rel)) (p : ℕ) (z : Option d.Tables) : Prop where
  fail : z = none → ∀ X, g.Side X → g.cut X ≤ p → False
  ok : ∀ t, z = some t → (∃ k ≤ p, g.Feasible t.1 k ∧ ¬ g.Can t.1 g.src g.dst) ∧
    (∀ v, t.2.1 v = true ↔ g.Can t.1 g.src v) ∧
    (∀ v, t.2.2 v = true ↔ g.Can t.1 v g.dst)

end DFVS.Indexed.Data
