import DFVS.RamReach
import DFVS.Visits

/-!
# RAM scans for the two filters

A shared linked representation of the residual graph and seed list serves
all the projections of a family of sides. Each invocation receives the
corresponding boundary as an indexed input bit table. We charge the first
halting times of the actual marking instructions, including initialization
from arbitrary scratch memory. Obtaining these inputs and comparing the
output tables are separate operations outside the marking time proved here.
-/

namespace DFVS.RamFilter
open Finset Function Cut RamReach
open Compression (arcCount)
open scoped Classical
noncomputable section

variable {n m : ℕ} {a : Input n m} {A : Fin n → List (Fin n)}
  {G : Fin n → Fin n → Prop} {S C : Finset (Fin n)}

/-- Supply a new read-only bit table, sharing all the chain data. -/
def masked (a : Input n m) (X : Finset (Fin n)) : Input n m :=
  {a with gone := fun v => decide (v ∈ X)}

private theorem masked_chain {p : Ptr m} {L : List (Fin n)}
    (h : Chain a p L) (X : Finset (Fin n)) : Chain (masked a X) p L := by
  induction h with
  | nil => exact .nil
  | cons p _ ih => exact .cons p ih

theorem masked_represents (h : Represents a A ∅ S.toList) (X : Finset (Fin n)) :
    Represents (masked a X) A X S.toList :=
  ⟨masked_chain h.seed X, fun v => masked_chain (h.row v) X, by simp [masked]⟩

/-- First halting time, with a default on malformed input. This quantity
is used to measure executions, and is never queried by the machine. -/
def time (a : Input n m) (pos : Bool) (w : Work n) : ℕ :=
  if h : ∃ t : ℕ, ((step a)^[t] (initial pos w)).1 = .halt then Nat.find h else 0

def finish (a : Input n m) (pos : Bool) (w : Work n) : Config n m :=
  (step a)^[time a pos w] (initial pos w)

/-- The finite set denoted by an indexed output table. -/
def marks (a : Input n m) (pos : Bool) (w : Work n) : Finset (Fin n) :=
  univ.filter fun v => (finish a pos w).2.mark v

/-- The timing and the bits come from the same execution. -/
structure Stops (a : Input n m) (pos : Bool) (w : Work n) (b : ℕ) (R : Finset (Fin n)) :
    Prop where
  halt : (finish a pos w).1 = .halt
  first : ∀ j < time a pos w, ((step a)^[j] (initial pos w)).1 ≠ .halt
  bound : time a pos w ≤ b
  result : marks a pos w = R

theorem stops_of_correctAt {pos : Bool} {d b : ℕ} {R : Finset (Fin n)}
    (h : CorrectAt a pos d R) (hd : d ≤ b) (w : Work n) : Stops a pos w b R := by
  have hex : ∃ t : ℕ, ((step a)^[t] (initial pos w)).1 = .halt := ⟨d,(h w).1⟩
  have ht : time a pos w = Nat.find hex := dif_pos hex
  have hle : time a pos w ≤ d := ht.trans_le (Nat.find_min' hex (h w).1)
  have he : (finish a pos w).1 = .halt := by
    rw [finish,ht]
    exact Nat.find_spec hex
  have hfix : step a (finish a pos w) = finish a pos w := by
    generalize finish a pos w = c at *
    rcases c with ⟨pc,w'⟩
    change pc = _ at he
    subst pc
    rfl
  have hf : (step a)^[d] (initial pos w) = finish a pos w := by
    rw [← Nat.sub_add_cancel hle,iterate_add_apply]
    exact iterate_fixed hfix _
  refine ⟨he,?_,hle.trans hd,?_⟩
  · intro j hj
    rw [ht] at hj
    exact Nat.find_min hex hj
  ext v
  rw [marks,mem_filter, and_iff_right (mem_univ v),← hf]
  exact (h w).2 v

/-- The two kinds of row needed by the solver. Each mask can be supplied
with arbitrary mutable memory independently of the other calls. -/
structure Rows (a : Input n m) (G : Fin n → Fin n → Prop) (C S : Finset (Fin n)) :
    Prop where
  positive : ∀ Z w, Stops (masked a Z) true w (23 * (n + arcCount (residual G C)))
    (ahead G C S Z)
  ordinary : ∀ Z w, Stops (masked a Z) false w (23 * (n + arcCount (residual G C)))
    (seen (residual G C) Z S)

/-- Any ordering of the simple adjacency lists works. In particular the
lists need not be the canonical enumeration used in the definitions. -/
theorem indexed_filters (hn : 0 < n) (ha : Represents a A ∅ S.toList)
    (hl : Scan.Represents A (residual G C)) : Rows a G C S := by
  constructor
  · intro Z w
    have he := (hl.front ∅ S Z).1
    have he' := ((Scan.lists_represents (residual G C)).front ∅ S Z).1
    simp only [empty_union] at he he'
    rw [ahead,aheadRun,he',← he]
    apply stops_of_correctAt ((masked_represents ha Z).positive_linear (nodup_toList _))
    rw [hl.entries_eq]
    omega
  intro Z w
  rw [seen_eq,← (hl.reach Z S).1]
  apply stops_of_correctAt (masked_represents ha Z).run_linear
  have hS := card_le_univ S
  rw [Fintype.card_fin] at hS
  rw [length_toList,hl.entries_eq]
  omega

/-- A single layout of exactly one chain cell per live arc and per source
works for every family and for either projection mode. -/
theorem exists_layout (hn : 0 < n) (G : Fin n → Fin n → Prop) (C S : Finset (Fin n)) :
    ∃ a : Input n (S.card + arcCount (residual G C)),
      Represents a (Scan.lists (residual G C)) ∅ S.toList ∧ Rows a G C S := by
  have hl := Scan.lists_represents (residual G C)
  have hex : ∀ k, k = S.toList.length + Scan.entries (Scan.lists (residual G C)) →
      ∃ a : Input n k, Represents a (Scan.lists (residual G C)) ∅ S.toList := by
    intro k hk
    subst k
    exact exists_input _ _ _
  obtain ⟨a,ha⟩ := hex (S.card + arcCount (residual G C)) (by rw [length_toList,hl.entries_eq])
  exact ⟨a,ha,indexed_filters hn ha hl⟩

abbrev Scratch (n : ℕ) := Finset (Fin n) → Work n

/-- One positive scan per distinct boundary, as in `Cut.filterBoundaries`. -/
def boundaryTime (a : Input n m) (H : Fin n → Fin n → Prop)
    (F : Finset (Finset (Fin n))) (w : Scratch n) : ℕ :=
  ∑ Z ∈ F.image (boundary H), time (masked a Z) true (w Z)

/-- One ordinary scan per side, as in `Cut.filterGates`. -/
def gateTime (a : Input n m) (H : Fin n → Fin n → Prop)
    (F : Finset (Finset (Fin n))) (w : Scratch n) : ℕ :=
  ∑ Y ∈ F, time (masked a (boundary H Y)) false (w Y)

/-- Both projection costs can be covered simultaneously for the same
family, although each invocation of a filter uses only one of them. -/
theorem Rows.times (h : Rows a G C S) (F : Finset (Finset (Fin n))) (w₁ w₂ : Scratch n) :
    boundaryTime a (residual G C) F w₁ + gateTime a (residual G C) F w₂ ≤
      46 * F.card * (n + arcCount (residual G C)) := by
  let N := n + arcCount (residual G C)
  have hb : boundaryTime a (residual G C) F w₁ ≤ F.card * (23*N) := by
    refine le_trans (sum_le_card_nsmul _ _ (23*N) (fun Z _ => (h.positive Z (w₁ Z)).bound)) ?_
    rw [nsmul_eq_mul,Nat.cast_id]
    exact Nat.mul_le_mul_right _ card_image_le
  have hg : gateTime a (residual G C) F w₂ ≤ F.card * (23*N) := by
    refine le_trans (sum_le_card_nsmul _ _ (23*N)
      (fun Y _ => (h.ordinary (boundary (residual G C) Y) (w₂ Y)).bound)) ?_
    rw [nsmul_eq_mul,Nat.cast_id]
  exact (Nat.add_le_add hb hg).trans_eq (by unfold N; ring)

/-- Comparison with the first quadratic reserve in `treeCharge`. -/
theorem Rows.quadratic (h : Rows a G C S) (F : Finset (Finset (Fin n))) (w₁ w₂ : Scratch n) :
    boundaryTime a (residual G C) F w₁ + gateTime a (residual G C) F w₂ ≤
      12 * (F.card+1)^2 * (n + arcCount (residual G C)) := by
  refine (h.times F w₁ w₂).trans (Nat.mul_le_mul_right _ ?_)
  generalize F.card = k
  cases k with
  | zero => decide
  | succ k =>
    rw [sq]
    simp only [add_mul,mul_add,one_mul,mul_one]
    omega

/-- Apply the bound to the actual family and charge returned by the
single-pass side search, for any choice of its parameters. -/
theorem Rows.measured (h : Rows a G C S) (W T U : Finset (Fin n)) (p : ℕ)
    (w₁ w₂ : Scratch n) :
    let H := residual G C
    let r := measuredSides H W S T U p
    boundaryTime a H r.1 w₁ + gateTime a H r.1 w₂ ≤ 12 * r.2 := by
  dsimp only
  rw [measuredSides_eq]
  refine (h.quadratic _ w₁ w₂).trans ?_
  unfold activeVisits treeCharge
  dsimp only
  rw [Fintype.card_fin,mul_assoc]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply Nat.mul_le_mul_right
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

/-- Feeding the two indexed outputs into the original filter expressions
preserves their values. Only the marking times above are machine bounds. -/
theorem Rows.boundaries_eq (h : Rows a G C S) (p : ℕ) (F : Finset (Finset (Fin n)))
    (w : Scratch n) :
    (let B := F.image (boundary (residual G C))
     let rows := B.toList.map fun Z => (Z, marks (masked a Z) true (w Z))
     ((rows.filter fun z => decide (z.1.card = p) && rows.all fun q =>
       decide (q.1.card ≤ p → z.2 ⊆ q.2 → q.2 ⊆ z.2 ∧ z.1 ⊆ q.1)).map Prod.fst).toFinset) =
    filterBoundaries G C S p F := by
  have he : (fun Z => (Z,marks (masked a Z) true (w Z))) =
      (fun Z => (Z,ahead G C S Z)) :=
    funext fun Z => congrArg (Prod.mk Z) (h.positive Z (w Z)).result
  rw [he]
  rfl

theorem Rows.gates_eq (h : Rows a G C S) (T : Finset (Fin n))
    (F : Finset (Finset (Fin n))) (w : Scratch n) :
    (let H := residual G C
     let P := F.image fun Y => marks (masked a (boundary H Y)) false (w Y)
     P.filter fun R => P.toList.all fun Y =>
       decide (R ⊆ Y → price H T Y ≤ price H T R → Y ⊆ R)) =
    filterGates (residual G C) S T F := by
  have he : (fun Y => marks (masked a (boundary (residual G C) Y)) false (w Y)) =
      (fun Y => seen (residual G C) (boundary (residual G C) Y) S) :=
    funext fun Y => (h.ordinary _ (w Y)).result
  dsimp only
  rw [he]
  rfl

end
end DFVS.RamFilter
