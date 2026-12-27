import DFVS.Arcs
import DFVS.Compression
import DFVS.Lift

/-!
Weighted compression with a known feedback set and arc projection.
The recursive decomposition is proved directly in DFVS.Decompose.
-/

namespace DFVS.Compression

open Finset
open scoped Classical

variable {V E : Type*} {G : V → V → Prop} {W : Finset V} {k : ℕ}

noncomputable def arcCount [Fintype V] (G : V → V → Prop) : ℕ :=
  (univ.filter (fun p : V × V => G p.1 p.2)).card

/-- Charge a call at outer budget j with the worst possible values h=j+1
and b=j. The size of any induced subgraph is bounded by n+m. -/
def charge (a c n m j : ℕ) := disjointTime a c (j+1) j n m

theorem charge_dominates {a c h b n m j n' m' : ℕ}
    (hh : h ≤ j+1) (hb : b ≤ j) (hn : n' ≤ n) (hm : m' ≤ m) :
    disjointTime a c h b n' m' ≤ charge a c n m j := by
  apply Nat.mul_le_mul _ (Nat.add_le_add hn hm)
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left a hb) (logStar_mono hh))
    (Nat.mul_le_mul_left c (by omega))

theorem weighted_sum_le (a c k w n m : ℕ) :
    w * ∑ j ∈ range (k+1), 2 ^ (j+1) * charge a c n m j ≤
      2 * psi a c k * w * (n+m) := by
  rw [mul_sum]
  apply le_trans _ (arbitrary_compression_time_le a c k w n m)
  apply sum_le_sum
  intro j _
  exact Nat.mul_le_mul_left w (compression_time_le a c n m le_rfl le_rfl)

abbrev KnownOracle (V : Type*) :=
  (V → V → Prop) → Finset V → ℕ → Run V

variable [Fintype V] {solve : Solver V}

/-- Fix an enumeration of the vertices. The compression routine itself accepts
any linear order. -/
noncomputable def oracle (solve : Solver V) (a c : ℕ) : KnownOracle V :=
  letI := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  fun G W k => minimum solve G W (charge a c (Fintype.card V) (arcCount G)) k

/-- The compression premise of Theorem 3, including the empty known set.
In this cost model no disjoint call is charged for an empty set. -/
def KnownBound (Ψ : ℕ → ℕ) (r : KnownOracle V) : Prop :=
  ∀ G W k, FVS G W → Minimum G k (r G W k) ∧
    (r G W k).work ≤ Ψ k * W.card * (Fintype.card V + arcCount G)

theorem oracle_bound (hs : DisjointCorrect solve) (a c : ℕ) :
    KnownBound (fun k => 2 * psi a c k) (oracle solve a c) := by
  let _ := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  intro G W k hW
  refine ⟨minimum_correct hs hW, ?_⟩
  exact (minimum_bound hs hW).trans (weighted_sum_le a c k W.card _ _)

/-- Without recursive compression we can use all vertices as a known set.
This gives a direct full-instance search, with an extra factor n. -/
theorem direct (hs : DisjointCorrect solve) (a c : ℕ) (G : V → V → Prop) (k : ℕ) :
    Minimum G k (oracle solve a c G univ k) ∧
    (oracle solve a c G univ k).work ≤
      2 * psi a c k * Fintype.card V * (Fintype.card V + arcCount G) := by
  simpa only [card_univ] using oracle_bound hs a c G univ k
    (show FVS G univ from fun v p => p.left (mem_univ v))

def ArcCorrect (tail head : E → V) (k : ℕ) (r : Run E) : Prop :=
  (∀ D, r.out = some D → D.card ≤ k ∧ Arcs.FAS tail head D) ∧
  (r.out = none → ∀ D : Finset E, D.card ≤ k → ¬ Arcs.FAS tail head D)

variable [Fintype E]

omit [Fintype V] in
/-- Keep just the subdivision vertices in a returned feedback vertex set. -/
noncomputable def projectRun (r : Run (Arcs.Node V E k)) : Run E :=
  ⟨r.out.map Arcs.project, r.work⟩

omit [Fintype V] in
theorem project_correct {tail head : E → V} {r : Run (Arcs.Node V E k)}
    (h : Correct (Arcs.subdivide tail head k) k r) :
    ArcCorrect tail head k (projectRun r) := by
  constructor
  · intro D hd
    obtain ⟨X, hx, rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨hb, hf⟩ := h.1 X hx
    exact ⟨(Arcs.project_card X).trans hb, Arcs.toFAS hf hb⟩
  · intro hn D hd hf
    exact h.2 (Option.map_eq_none_iff.mp hn) (Arcs.lift k D)
      (by simpa using hd) (Arcs.lift_fvs hf k)

end DFVS.Compression
