import DFVS.Select
import DFVS.Blocks

/-!
# Sharing the last flow between the root query and the median scan

Accounting here is in graph visits. A residual search, SCC pass or traversal
of the forward/reverse incidence lists is charged by the number of nodes
plus twice the number of wires. The SCC numbering uses two DFS passes,
with the bound proved in Flow.Network.numbering_visits.
-/

namespace DFVS.Recursive
open Finset Cut Cut.Net Flow.Network
open scoped Classical
noncomputable section
universe u
variable {q : Graph.{u}} {v : q.V} {B : Finset q.V} {k : ℕ}

/-- Only the last residual graph and its sink-reachability set are needed
to reproduce the result of the root query. The median selector takes the
same finalFlow, so the augmentation loop need not be repeated. -/
theorem rootQuery_final :
    rootQuery q v B k =
    let g := rootNet q v B k
    let f := finalFlow q v B k
    if g.Can f g.src g.dst then none else some (decode (g.far f)) := by
  let g := rootNet q v B k
  change (g.query k).map decode = _
  rw [query,(capped_spec g k _).1,lastFlow_eq]
  dsimp only [finalFlow]
  split <;> rfl

/-- Two precomputed reachability tables make every entry test local. -/
def srcTable (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) :=
  let g := rootNet q v B k
  (Explore.traverse g (finalFlow q v B k)).1.seen

theorem entry_lookup (o : Order q v B k) (u : q.V) :
    o.entry u =
      if orig u ∈ srcTable q v B k then 0
      else if orig u ∈ (rootNet q v B k).far (finalFlow q v B k) then o.rank (orig u)+1
      else Fintype.card (Node q.V)+1 := by
  unfold Order.entry srcTable
  simp only [(Explore.traverse_spec (rootNet q v B k) (finalFlow q v B k)).2.1,mem_far,ite_not]

/-- The event and output passes take already computed tables. In particular,
neither function passed to map or filter below performs a graph traversal. -/
def pickTables (q : Graph) (src far : Finset (Node q.V)) (rank : Node q.V → ℕ) :
    Finset q.V × Finset q.V :=
  let d := Fintype.card (Node q.V)
  let entry := fun u : q.V =>
    if orig u ∈ src then 0 else if orig u ∉ far then d+1 else rank (orig u)+1
  let events := (univ : Finset q.V).toList.map entry ++
    (edges q.G).toList.map (fun e => max (entry e.1) (entry e.2))
  let side := fun i : ℕ =>
    univ.filter fun u : q.V => orig u ∈ src ∨ (rank (orig u) < i ∧ orig u ∈ far)
  let a := histogram (d+1) events
  match (scan a q.size (d+1)).1 with
  | none => (side d,univ)
  | some 0 => (∅,side 0)
  | some (i+1) => (side i,side (i+1))

/-- Prepare the forward, reverse and SCC tables once for the returned flow. -/
def selectFlow (q : Graph) (g : Flow.Network (Node q.V) (Edge q.G)) (f : Edge q.G → ℕ)
    (tab : Explore.Rows (Node q.V) (Edge q.G)) :=
  let src := (Explore.traverseWith g tab f).1.seen
  let far := g.farWithRows f
  let rank := (numbering g f).rank
  pickTables q src far rank

theorem selectFlow_eq (q : Graph) (v : q.V) (B : Finset q.V) (k : ℕ) :
    selectFlow q (rootNet q v B k) (finalFlow q v B k) (Explore.rows (rootNet q v B k)).1 =
      Order.pick (q := q) (v := v) (B := B) (k := k) (numbering _ _) := by
  unfold selectFlow Order.pick mass
  rw [Explore.traverse_rows,farWithRows_eq]
  rw [induce_univ]
  rfl

/-- Graph scans for augmenting paths, the two reachability tables, and the two
DFS passes for the reverse topological SCC numbering. Include the histogram increments, one
initialization and one scan over the bins, and two output-set filters. -/
def selectionVisits (o : Order q v B k) :=
  let nodes := Fintype.card (Node q.V)
  let wires := Fintype.card (Edge q.G)
  ((rootNet q v B k).calls k + 4) * (nodes + 2*wires) +
    o.events.length + 2*(nodes+1) + 2*Fintype.card q.V

theorem selectionVisits_le (o : Order q v B k) :
    selectionVisits o ≤ 80*(k+1)*q.size := by
  let n := Fintype.card q.V
  let m := Compression.arcCount q.G
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨v⟩
  have he : (edges q.G).card = m := rfl
  have hc := calls_le (rootNet q v B k) k
  have hq : q.size = n+m := rfl
  unfold selectionVisits
  rw [node_count,edge_count,o.events_length,he,hq]
  change ((rootNet q v B k).calls k + 4) * (2*n+2+2*(m+4*n)) + (n+m) +
    2*(2*n+2+1) + 2*n ≤ _
  have h1 := Nat.mul_le_mul (show (rootNet q v B k).calls k + 4 ≤ 5*(k+1) by omega)
    (show 2*n+2+2*(m+4*n) ≤ 12*(n+m) by omega)
  have h2 := Nat.le_mul_of_pos_left (n+m) (Nat.succ_pos k)
  change n+m ≤ (k+1)*(n+m) at h2
  rw [show 5*(k+1)*(12*(n+m)) = 60*((k+1)*(n+m)) by ring] at h1
  rw [mul_assoc 80]
  omega

end
end DFVS.Recursive
