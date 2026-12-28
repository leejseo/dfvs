import DFVS.RamFlowSafety
import DFVS.RamNet

/-!
# Word bounds for the indexed split-network queries

A code for a vertex or a wire is its position in the input address list.
These codes count the available names. The machine already takes the
names as indices and never searches for their positions. A parent cell
additionally carries a direction bit and two special codes. The two
stack modes use row pointers and darts respectively. All bounds below
hold throughout the execution, including the reverse search on success.
-/
namespace DFVS.RamFlow
open Flow Finset Function
universe u
variable {N E : Type u} [DecidableEq N] [DecidableEq E]
  {g : Network N E} {vs : List N} {es : List E} {n m p : ℕ}

/-- Codes 0 and 1 denote an unmarked vertex and the root. The remaining
codes distinguish the two orientations of every wire, including loops. -/
def parentCode (es : List E) : Option (Option (Dart E)) → ℕ
  | none => 0
  | some none => 1
  | some (some d) => 2 * es.idxOf d.2 + (if d.1 then 3 else 2)

theorem parentCode_le (he : Enum es) (x : Option (Option (Dart E))) :
    parentCode es x ≤ 2*es.length+1 := by
  rcases x with _|_|⟨b,e⟩
  · exact Nat.zero_le _
  · rw [parentCode]; omega
  have hl := List.idxOf_lt_length_iff.mpr (he.all e)
  cases b <;> simp [parentCode] <;> omega

theorem parentCode_injective (he : Enum es) : Injective (parentCode es) := by
  rintro (_|_|⟨_|_,e⟩) (_|_|⟨_|_,e'⟩) h <;> simp [parentCode] at h ⊢ <;>
    first | omega | exact (List.idxOf_inj (he.all _)).mp (by omega)

variable [Fintype N]

/-- Structural bounds on linked lists. During a scan each frame is a
suffix pointer into a stored row. At every send the leading update is
legal for the current value of its wire. -/
def ControlFits (g : Network N E) (n m : ℕ) (w : Banks N E) : PC N E → Prop
  | .wipe L => L.length ≤ n
  | .load L => L.length ≤ m
  | .clear L => L.length ≤ n
  | .scan T => T.length ≤ n ∧ T.flatten.length ≤ 2*m ∧
      ∀ L ∈ T, ∃ v, L <:+ w.rows v
  | .back _ L => L.length ≤ n
  | .send L => L.length ≤ n ∧ ∀ d R, L = d::R →
      (d.1 = true → w.flow d.2 < g.cap d.2) ∧
      (d.1 = false → 0 < w.flow d.2)
  | .halt _ => True

theorem Safe.control {s : State N E} (h : Safe g n m p s) :
    ControlFits g n m s.2.2 s.2.1 := by
  rcases s with ⟨a,pc,w⟩
  have hs := h.phase
  cases pc with
  | wipe | clear => exact hs.1
  | load L =>
    change cells w.rows + 2*L.length ≤ 2*m at hs
    change L.length ≤ m
    omega
  | scan T =>
    change StackSafe g w.rows w.flow w.parent T n m at hs
    refine ⟨(Nat.le_add_right ..).trans hs.depth,(Nat.le_add_right ..).trans hs.darts,?_⟩
    intro l hl
    obtain ⟨v,_,hv⟩ := hs.frame l hl
    exact ⟨v,hv⟩
  | back v L =>
    obtain ⟨A,_,hl,_⟩ := hs
    exact (Nat.le_add_left ..).trans hl
  | send L =>
    obtain ⟨hl,hr⟩ : L.length ≤ n ∧ Replay g w.flow L := hs
    refine ⟨hl,?_⟩
    rintro d R rfl
    rw [Replay] at hr
    have hu := hr.1
    constructor
    · intro e; simpa [usable,e] using hu
    intro e; simpa [usable,e] using hu
  | halt => trivial

/-- The bit width covers even a null-terminated pointer to the last
cell, all encoded parents and the countdowns outside the machine. -/
structure Fits (g : Network N E) (vs : List N) (es : List E) (start : E → ℕ)
    (p bits : ℕ) : Prop where
  nodes : vs.length < 2^bits
  darts : 2*es.length+1 < 2^bits
  names : Injective (fun x => vs.idxOf x) ∧ ∀ x, vs.idxOf x < 2^bits
  codes : Injective (parentCode es) ∧ ∀ y, parentCode es y < 2^bits
  budget : p < 2^bits
  clock : deadline vs.length es.length p < 2^bits
  capacity : ∀ e, g.cap e < 2^bits
  initialFlow : ∀ e, start e ≤ g.cap e
  live : ∀ j : ℕ,
    let s := (step g vs es start)^[j] (initial vs p blank)
    Safe g vs.length es.length p s ∧ ControlFits g vs.length es.length s.2.2 s.2.1

theorem fits_of_deadline {start : E → ℕ} {bits : ℕ}
    (hv : Enum vs) (he : Enum es) (hc : ∀ e, g.cap e < 2^bits)
    (hs : ∀ e, start e ≤ g.cap e) (ht : deadline vs.length es.length p < 2^bits) :
    Fits g vs es start p bits := by
  have hd := ht
  unfold deadline at hd
  have hm : 4*vs.length + 2*es.length + 3 ≤ (p+1)*(4*vs.length + 2*es.length + 3) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos p)
  have hp := Nat.le_mul_of_pos_right (p+1)
    (by omega : 0 < 4*vs.length + 2*es.length + 3)
  have hn : vs.length < 2^bits := by omega
  have he' : 2*es.length+1 < 2^bits := by omega
  refine ⟨hn,he',⟨?_,?_⟩,⟨parentCode_injective he,fun y =>
    (parentCode_le he y).trans_lt he'⟩,by omega,ht,hc,hs,?_⟩
  · exact fun x _ hh => (List.idxOf_inj (hv.all x)).mp hh
  · exact fun x => (List.idxOf_lt_length_iff.mpr (hv.all x)).trans hn
  intro j
  have h := safe_iterate hv es start hs p j
  exact ⟨h,h.control⟩

theorem Fits.bank_words {start : E → ℕ} {bits : ℕ}
    (h : Fits g vs es start p bits) (j : ℕ) :
    let s := (step g vs es start)^[j] (initial vs p blank)
    s.1 < 2^bits ∧ cells s.2.2.rows < 2^bits ∧
    (∀ v, parentCode es (s.2.2.parent v) < 2^bits) ∧
    (∀ e, s.2.2.flow e < 2^bits) := by
  have hs := (h.live j).1
  exact ⟨hs.counter.trans_lt h.budget,hs.storage.trans_lt
    (lt_trans (Nat.lt_succ_self _) h.darts),fun _ => h.codes.2 _,
    fun e => (hs.flow e).trans_lt (h.capacity e)⟩

end DFVS.RamFlow

namespace DFVS.Indexed.Data
open Flow Cut Net
variable {V : Type} (d : Data V)

/-- One word width for the search, the reverse pass and both clocks. -/
def flowWidth (p : ℕ) := d.vol.log2 + (p+1).log2 + 11

theorem flowWidth_le (p : ℕ) : d.flowWidth p ≤ d.vol.log2 + p + 11 := by
  have hp : (p+1).log2 < p+1 := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
  unfold flowWidth
  omega

theorem flowWidth_fit (p : ℕ) : 512*(p+1)*d.vol < 2^(d.flowWidth p) := by
  have h₁ : d.vol < 2^(d.vol.log2 + 1) :=
    (Nat.log2_lt (by unfold vol; omega)).mp (Nat.lt_succ_self _)
  have h₂ : p+1 < 2^((p+1).log2+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  refine (Nat.mul_lt_mul_of_pos_left h₁ (by omega : 0 < 512*(p+1))).trans_le ?_
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 512 h₂.le)).trans_eq ?_
  rw [show (512 : ℕ) = 2^9 by decide,← pow_add,← pow_add]
  unfold flowWidth
  congr 1
  omega

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem net_deadline (d : Data V) (p b : ℕ) (hb : b ≤ p) :
    RamFlow.deadline d.nodes.val.length d.wires.val.length b < 2^(d.flowWidth p) := by
  have hN : d.nodes.val.length + d.wires.val.length ≤ 6*d.vol := by
    rw [nodes_length,wires_length,vol]
    omega
  have hn : 0 < d.nodes.val.length := by rw [nodes_length]; omega
  refine lt_of_le_of_lt ((RamFlow.deadline_le _ _ b hn).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 10 (Nat.succ_le_succ hb)) hN)) ?_
  refine lt_of_le_of_lt ?_ (d.flowWidth_fit p)
  exact le_trans (b := 60*(p+1)*d.vol) (by exact le_of_eq (by rw [Nat.succ_eq_add_one]; ring))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

/-- The forward search and all possible successful reverse invocations
of this particular indexed query fit the same word size. -/
theorem Valid.flow_words {d : Data V} (hd : d.Valid)
    (W S T U : Mask V) (p : ℕ) (I D : Mask V) :
    let g := d.net W S T U p I D
    let width := d.flowWidth p
    RamFlow.Fits g d.nodes.val d.wires.val (fun _ => 0) p width ∧
    (∀ t, (d.flowTables W S T U p I D).val = some t →
      RamFlow.Fits g.reverse d.nodes.val d.wires.val t.1 0 width) ∧
    (d.query W S T U p I D).time < 2^width := by
  dsimp only
  have hcap (e : Edge d.rel) : (d.net W S T U p I D).cap e < 2^(d.flowWidth p) := by
    rw [net_eq]
    have hc := capacities (G := d.rel) (W := read W) (S := read S) (T := read T)
      (U := read U) (I := read I) (D := read D) (p := p) e
    have h₁ : 0 < d.vol := Nat.succ_pos _
    have h₂ := Nat.le_mul_of_pos_right (512*(p+1)) h₁
    have h₃ := d.flowWidth_fit p
    omega
  refine ⟨RamFlow.fits_of_deadline hd.nodes_enum hd.wires_enum hcap
    (fun _ => Nat.zero_le _) (net_deadline d p p le_rfl),?_,
    (hd.query_time W S T U p I D).trans_lt (d.flowWidth_fit p)⟩
  intro t ht
  obtain ⟨⟨_,_,hf,_⟩,_,_⟩ := (hd.flowTables_spec W S T U p I D).ok t ht
  exact RamFlow.fits_of_deadline hd.nodes_enum hd.wires_enum hcap hf.1
    (net_deadline d p 0 (Nat.zero_le _))

end DFVS.Indexed.Data
