import DFVS.RamBridge
import DFVS.RamCycle

/-!
# Checking proposed deletion sets

One input record supplies two read-only bit banks X and U. Only the current
record needs to be resident. The list describes the stream supplied by the
producer, not an array addressed by a possibly exponential index.
The cost of producing the records is separate.
-/
namespace DFVS.RamStream
open Finset Compression RamCheck RamCycle
variable {n : ℕ}
abbrev Packet (n : ℕ) := Bits n × Bits n

/-- Allow four scratch writes per vertex to reset the DFS, and four
control transitions to receive the record, enter the test, combine
the flags and either resume or return. -/
def check (g : Input n) (m b : ℕ) (W : Bits n) (p : Packet n) : Bool × ℕ :=
  let ok := RamCheck.run p.1 p.2 W b
  let r := runFor (g.withMask p.1) (3*n+m+1)
  (ok && r.1.isNone, 3*n+1 + 4*n + r.2 + 4)

/-- The output is a reference to the first successful deletion mask.
Elapsed time is an observation, never a register used for control. -/
def consume (g : Input n) (m b : ℕ) (W : Bits n) :
    List (Packet n) → Option (Bits n) × ℕ
  | [] => (none,1)
  | p::ps =>
    let t := check g m b W p
    if t.1 then (some p.1,t.2)
    else
      let r := consume g m b W ps
      (r.1,t.2 + r.2)

def encode (s : Profile.St (Fin n)) : Packet n := (bits s.1,bits s.2)

theorem check_spec (g : Input n) (m b : ℕ) (hm : m = g.arcs)
    (W : Finset (Fin n)) (s : Profile.St (Fin n)) :
    let t := check g m b (bits W) (encode s)
    (t.1 = true ↔ accept g.graph W b s) ∧ t.2 ≤ 10*n + m + 6 := by
  obtain ⟨he,_,hc⟩ := runFor_spec (g.withMask (bits s.1)) (m := m) hm
  dsimp only [check,encode]
  constructor
  · simp only [Bool.and_eq_true,RamCheck.run_spec,Option.isNone_iff_eq_none,he,
      Input.withMask_graph,Input.withMask_removed,members_bits,accept]
    tauto
  · omega

theorem consume_spec (g : Input n) (m b : ℕ) (hm : m = g.arcs)
    (W : Finset (Fin n)) (xs : List (Profile.St (Fin n))) :
    let r := consume g m b (bits W) (xs.map encode)
    r.1.map members = (xs.find? fun s => decide (accept g.graph W b s)).map Prod.fst ∧
    r.2 ≤ 1 + xs.length * (10*n + m + 6) := by
  induction xs with
  | nil => simp [consume]
  | cons s xs ih =>
    obtain ⟨he,hc⟩ := check_spec g m b hm W s
    obtain ⟨ih₁,ih₂⟩ := ih
    simp only [List.map_cons,consume,List.find?_cons,List.length_cons]
    rw [Nat.succ_mul xs.length]
    by_cases ha : accept g.graph W b s
    · rw [if_pos (he.mpr ha),decide_eq_true ha]
      exact ⟨by simp [encode], by omega⟩
    · rw [if_neg (mt he.mp ha),decide_eq_false ha]
      exact ⟨ih₁,by omega⟩

/-- The original sequence, in the original order. This specifies the
inputs to the consumer, not the cost of generating branches. -/
noncomputable def states (g : Input n) (W : Finset (Fin n)) (b : ℕ) :=
  let rows := (univ : Finset (Branch W.card b)).toList.map
    (fun q => q.1.executeVisits g.graph W q.2)
  rows.map Prod.fst

theorem volume (g : Input n) (hg : g.Simple) (W : Finset (Fin n)) (b : ℕ) :
    (states g W b).length * (n+g.arcs) ≤ (measuredCall g.graph W b).work := by
  rw [measuredCall_work]
  simp only [states,List.length_map,length_toList,totalVisits]
  have h := sum_le_sum (s := (univ : Finset (Branch W.card b)))
    (fun q _ => ticket_scan g hg W q)
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using h

theorem measured (g : Input n) (hg : g.Simple)
    (W : Finset (Fin n)) (hw : W.Nonempty) (b : ℕ) :
    let r := consume g g.arcs b (bits W) ((states g W b).map encode)
    r.1.map members = (measuredCall g.graph W b).out ∧
    r.2 ≤ 1 + 16 * (measuredCall g.graph W b).work := by
  obtain ⟨he,hc⟩ := consume_spec g g.arcs b rfl W (states g W b)
  refine ⟨he,hc.trans (Nat.add_le_add_left ?_ _)⟩
  have hn : 0 < n := by
    obtain ⟨v,_⟩ := hw
    exact (Nat.zero_le _).trans_lt v.isLt
  calc
    _ ≤ (states g W b).length * (16 * (n + g.arcs)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 16 * ((states g W b).length * (n + g.arcs)) := by rw [mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (volume g hg W b)
end DFVS.RamStream
