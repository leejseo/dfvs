import DFVS.RamNetBase
import DFVS.RamFlow
import DFVS.Chain

/-!
# Split-network queries by indexed flow and residual searches

The program counts both address lists before starting the flow clock.
On success the last search already gives the forward marks. A single
additional search on the reversed network supplies the backward marks.
The two masks read the tag bits of the respective parent banks directly.
The query interface also writes the decoded original vertices to a
fresh output bit table.
-/

namespace DFVS.Indexed
open Flow Function Finset Cut Net
namespace Data

section
variable {N E : Type} [DecidableEq N] [DecidableEq E]

private def loops (g : Network N E) (vs : List N) (es : List E) (f : E → ℕ) (p : ℕ) :
    Code (RamFlow.State N E) := do
  let n ← Code.size vs
  let m ← Code.size es
  Code.clock (RamFlow.step g vs es f) (RamFlow.deadline n m p)
    (RamFlow.initial vs p RamFlow.blank)

private theorem loops_val (g : Network N E) (vs : List N) (es : List E) (f : E → ℕ) (p : ℕ) :
    (loops g vs es f p).val = RamFlow.run g vs es f p RamFlow.blank := by
  simp only [loops,Code.val_bind,Code.val_size,Code.val_clock,RamFlow.run]

private theorem loops_time (g : Network N E) (vs : List N) (es : List E) (f : E → ℕ) (p : ℕ) :
    (loops g vs es f p).time =
      RamFlow.deadline vs.length es.length p + 2*(vs.length + es.length) + 5 := by
  simp only [loops,Code.time_bind,Code.val_size,Code.time_size,Code.time_clock]
  omega

end

variable {V : Type} [Fintype V] [DecidableEq V] (d : Data V)

private def tablesFrom (g : Network (Node V) (Edge d.rel)) (vs : List (Node V))
    (es : List (Edge d.rel)) (p : ℕ) : Code (Option d.Tables) := do
  let state ← loops g vs es (fun _ => 0) p
  match RamFlow.output state with
  | none => return none
  | some t =>
    let rev ← loops g.reverse vs es t.flow 0
    return some (t.flow, fun u => (t.parent u).isSome, fun v => (rev.2.2.parent v).isSome)

private theorem tablesFrom_val (g : Network (Node V) (Edge d.rel)) (vs : List (Node V))
    (es : List (Edge d.rel)) (p : ℕ) :
    (d.tablesFrom g vs es p).val = (RamFlow.solveWith g vs es p).map fun t =>
      (t.flow, fun u => (t.parent u).isSome,
        fun v => (RamFlow.reach g.reverse vs es t.flow v).isSome) := by
  simp only [tablesFrom,Code.val_bind,loops_val]
  unfold RamFlow.solveWith
  cases RamFlow.output (RamFlow.run g vs es (fun _ => 0) p RamFlow.blank) with
  | none => rfl
  | some t => simp only [Code.val_bind,loops_val,Code.val_pure,RamFlow.reach,Option.map_some]

private theorem tablesFrom_spec (g : Network (Node V) (Edge d.rel)) {vs : List (Node V)}
    {es : List (Edge d.rel)} (hv : RamFlow.Enum vs) (he : RamFlow.Enum es) (p : ℕ) :
    TablesSpec g p (d.tablesFrom g vs es p).val := by
  rw [tablesFrom_val]
  obtain ⟨hc,hm⟩ := RamFlow.solveWith_spec g hv he p
  unfold RamFlow.solve at hc
  cases hz : RamFlow.solveWith g vs es p with
  | none =>
    rw [hz] at hc
    exact ⟨fun _ => hc.1 rfl,by simp⟩
  | some t =>
    rw [hz] at hc
    refine ⟨by simp,?_⟩
    intro u hu
    cases hu
    exact ⟨hc.2 t.flow rfl,hm t hz,RamFlow.reverse_spec g hv he t.flow⟩

private theorem tablesFrom_time (g : Network (Node V) (Edge d.rel)) (vs : List (Node V))
    (es : List (Edge d.rel)) (p : ℕ) :
    (d.tablesFrom g vs es p).time ≤
      RamFlow.deadline vs.length es.length p + RamFlow.deadline vs.length es.length 0 +
        4*(vs.length + es.length) + 13 := by
  simp only [tablesFrom,Code.time_bind,loops_time]
  split
  · rw [Code.time_pure]
    omega
  simp only [Code.time_bind,loops_time,Code.time_pure]
  omega

/-- The clocks of both flow and reverse reachability are evaluated by
the same code semantics as the list and mask computations. -/
def flowTables (W S T U : Mask V) (p : ℕ) (I D : Mask V) : Code (Option d.Tables) := do
  let vs ← d.nodes
  let es ← d.wires
  d.tablesFrom (d.net W S T U p I D) vs es p

theorem Valid.flowTables_spec {d : Data V} (hd : d.Valid)
    (W S T U : Mask V) (p : ℕ) (I D : Mask V) :
    TablesSpec (d.net W S T U p I D) p (d.flowTables W S T U p I D).val := by
  simp only [flowTables,Code.val_bind]
  exact d.tablesFrom_spec _ hd.nodes_enum hd.wires_enum p

omit [DecidableEq V] in
private theorem split_deadline (p : ℕ) :
    RamFlow.deadline d.nodes.val.length d.wires.val.length p ≤ 60*((p+1)*d.vol) := by
  have hs : d.nodes.val.length + d.wires.val.length ≤ 6*d.vol := by
    rw [nodes_length,wires_length,vol]
    omega
  have hn : 0 < d.nodes.val.length := by rw [nodes_length]; omega
  refine (RamFlow.deadline_le _ _ _ hn).trans ((Nat.mul_le_mul_left _ hs).trans_eq ?_)
  ring

/-- In fact the bound on the clock is independent of validity of the
enumerations. Validity identifies its output with the mathematical query. -/
theorem flowTables_bound (W S T U : Mask V) (p : ℕ) (I D : Mask V) :
    (d.flowTables W S T U p I D).time ≤ 500*(p+1)*d.vol := by
  simp only [flowTables,Code.time_bind]
  have h := d.tablesFrom_time (d.net W S T U p I D) d.nodes.val d.wires.val p
  have h₁ := d.split_deadline p
  have h₂ := d.split_deadline 0
  have hs : d.nodes.val.length + d.wires.val.length ≤ 6*d.vol := by
    rw [nodes_length,wires_length,vol]
    omega
  have hv : 0 < d.vol := Nat.succ_pos _
  have hp : d.vol ≤ (p+1)*d.vol := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hn := d.nodes_time
  have he := d.wires_time
  rw [mul_assoc]
  omega

theorem Valid.flowTables_time {d : Data V} (_hd : d.Valid)
    (W S T U : Mask V) (p : ℕ) (I D : Mask V) :
    (d.flowTables W S T U p I D).time ≤ 500*(p+1)*d.vol :=
  d.flowTables_bound W S T U p I D

/-- The sink-reachability mask gives the complement of the farthest side.
The final pass writes its decoded original-vertex mask. -/
def query (W S T U : Mask V) (p : ℕ) (I D : Mask V) : Code (Option (Mask V)) := do
  let z ← d.flowTables W S T U p I D
  match z with
  | none => return none
  | some t =>
    let out ← d.materialize fun v => !t.2.2 (orig v)
    return some out

theorem Valid.query_time {d : Data V} (hd : d.Valid)
    (W S T U : Mask V) (p : ℕ) (I D : Mask V) :
    (d.query W S T U p I D).time ≤ 512*(p+1)*d.vol := by
  have ht := hd.flowTables_time W S T U p I D
  rw [mul_assoc] at ht
  have hv : d.vs.length + 1 ≤ d.vol := by unfold Data.vol; omega
  have hp : d.vol ≤ (p+1)*d.vol := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [query,Code.time_bind,mul_assoc]
  split <;> simp only [Code.time_bind,Code.time_pure,time_materialize] <;> omega

section
variable {N E : Type} [Fintype N] [Fintype E] [DecidableEq N] [DecidableEq E]
  {g : Network N E} {f : E → ℕ} {k p : ℕ}

/-- The final side is independent of the order of residual searches.
For the proof only, use the last side in the residual chain. -/
private theorem query_of_blocked (hf : g.Feasible f k) (hn : ¬ g.Can f g.src g.dst)
    (hk : k ≤ p) : g.query p = some (g.far f) := by
  let r := g.numbering f
  have hfar : r.side (Fintype.card N) = g.far f := by
    ext x
    rw [Network.Numbering.mem_side,Network.mem_far]
    exact ⟨fun h => h.elim (fun hx hy => hn (hx.trans hy)) And.right,
      fun h => Or.inr ⟨r.small _,h⟩⟩
  have hs := r.side_src hn (Fintype.card N)
  have hc := r.minimum hf hn (Fintype.card N)
  have hq := g.query_spec p (by intro e; exact hn (e ▸ Relation.ReflTransGen.refl))
  rw [← hfar]
  cases he : g.query p with
  | none => exact (hq.1 he _ hs (hc.le.trans hk)).elim
  | some A =>
    obtain ⟨ha,_,hm,hmax⟩ := hq.2 A he
    have hv := le_antisymm ((hm _ hs).trans hc.le) (hf.lower ha)
    exact congrArg some (Subset.antisymm (r.extremes hf ha hv).2 (hmax _ hs (hc.trans hv.symm).le))

end

/-- The decoded bit table agrees with the farthest minimum-cut query for
all masks, including inconsistent inclusion and exclusion requirements. -/
theorem Valid.query_val {d : Data V} (hd : d.Valid)
    (W S T U : Mask V) (p : ℕ) (I D : Mask V) :
    (d.query W S T U p I D).val.map read =
      farQuery d.rel (read W) (read S) (read T) (read U) p (read I) (read D) := by
  have hs := hd.flowTables_spec W S T U p I D
  rw [net_eq] at hs
  rw [← flowQuery_eq,flowQuery,query,Code.val_bind]
  let g := network d.rel (read W) (read S) (read T) (read U) (read I) (read D) p
  cases ht : (d.flowTables W S T U p I D).val with
  | none =>
    have hq : g.query p = none := by
      cases h : g.query p with
      | none => rfl
      | some B =>
        obtain ⟨hb,hc,_⟩ := (g.query_spec p (by simp [g,network,source,sink])).2 B h
        exact (hs.fail ht B hb hc).elim
    change _ = (g.query p).map decode
    rw [hq]
    rfl
  | some t =>
    obtain ⟨⟨k,hk,hf,hn⟩,_,hrev⟩ := hs.ok t ht
    rw [query_of_blocked hf hn hk]
    simp only [Code.val_bind,Code.val_pure,hd.materialize,Option.map_some]
    apply congrArg some
    ext v
    rw [mem_read,mem_decode,Flow.Network.mem_far,← hrev]
    simp

end Data
end DFVS.Indexed
