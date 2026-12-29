import NetNodes

/-!
# Input streams for the two searches on a split network

The wire array uses the indexed enumeration order. Parallel wires keep
distinct positions even if their three fields coincide. Both searches
use the same addresses. The reverse search exchanges endpoint roles.
-/
namespace DFVS.Flat.NetLayout
open Cut.Net
open Indexed (Mask Code)
open private arcWire arcWires vertexWires arcs_time from DFVS.RamNetBase
open private tablesFrom tablesFrom_val loops loops_time from DFVS.RamNet

variable {V : Type} [Fintype V] (d : Indexed.Data V)

def record {N E : Type} (h : N → ℕ) (g : Flow.Network N E) (e : E) :=
  [h (g.tail e), h (g.head e), g.cap e]

def stream (q : ℕ) (a : V → ℕ) (W S T U : Mask V) (p : ℕ) (I D : Mask V) :=
  d.wires.val.flatMap (record (NetNodes.key q a) (d.net W S T U p I D))

theorem length {N E : Type} (h : N → ℕ) (g : Flow.Network N E) (l : List E) :
    (l.flatMap (record h g)).length = 3*l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    have : (record h g e).length = 3 := rfl
    omega

theorem ordered (f : Edge d.rel → List ℕ) (r : V → List ℕ) (s : V × V → List ℕ)
    (hr : ∀ v, (vertexWires d v []).flatMap f = r v)
    (hs : ∀ a h, f (arcWire d a h) = s a) :
    d.wires.val.flatMap f = d.vs.flatMap r ++ d.es.flatMap s := by
  have arcs (L : List (V × V)) (h : ∀ ⦃x⦄, x ∈ L → x ∈ d.es) :
      (arcWires d L h).val.flatMap f = L.flatMap s := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      simp only [arcWires,Code.val_bind,Code.val_pure,List.flatMap_cons,hs,ih]
  simp only [Indexed.Data.wires,Code.val_bind,Code.val_back]
  induction d.vs with
  | nil => exact arcs _ _
  | cons v L ih =>
    rw [List.foldr_cons,List.flatMap_cons,← hr,List.append_assoc]
    simp only [vertexWires,List.flatMap_cons,ih,List.flatMap_nil,List.append_nil,
      List.append_assoc]

variable [DecidableEq V] (W S T U : Mask V) (p : ℕ) (I D : Mask V)

theorem value :
    (d.flowTables W S T U p I D).val =
      (RamFlow.solveWith (d.net W S T U p I D) d.nodes.val d.wires.val p).map (fun z =>
        (z.flow,fun x => (z.parent x).isSome,fun y =>
          (RamFlow.reach (d.net W S T U p I D).reverse d.nodes.val d.wires.val z.flow y).isSome)) := by
  simp only [Indexed.Data.flowTables,Code.val_bind,tablesFrom_val]

def clock (p : ℕ) :=
  RamFlow.deadline d.nodes.val.length d.wires.val.length p

theorem lower :
    4*d.vs.length + 2*d.es.length + 5 + clock d p +
      2*(d.nodes.val.length+d.wires.val.length) ≤ (d.flowTables W S T U p I D).time := by
  simp only [Indexed.Data.flowTables,Code.time_bind,tablesFrom,loops_time,clock]
  have n : d.nodes.time = 2*d.vs.length+1 := by
    rw [Indexed.Data.nodes,Code.time_back]
  have m : d.wires.time = 2*d.es.length+1+(2*d.vs.length+1)+1 := by
    simp only [Indexed.Data.wires,Code.time_bind,Code.time_back,arcs_time]
  omega

theorem budget : 7*d.vol ≤ (d.flowTables W S T U p I D).time := by
  apply le_trans _ (lower d W S T U p I D)
  have h (x : ℕ) : x ≤ (p+1)*x := Nat.le_mul_of_pos_left x (Nat.succ_pos _)
  rw [clock,RamFlow.deadline,Indexed.Data.nodes_length,Indexed.Data.wires_length,Indexed.Data.vol]
  have := h (4*(2*d.vs.length+2)+2*(d.es.length+4*d.vs.length)+3)
  omega

end DFVS.Flat.NetLayout
