import DFVS.Main

/-!
# Substituting a disjoint algorithm throughout the recursive search

A replacement call must agree on the actual returned set. Its charge
can differ by a fixed factor. We follow the first successful guess,
all vertex insertions and budget changes, and both induced subgraphs
at each recursive split. The scale factor applies once to the sum of
charges. The unchanged scans and decomposition charges are retained.
-/

namespace DFVS.RamLift
open Finset Compression
open Recursive (Graph Plan promote meteredSplit measuredSearch recombine)
open scoped Classical
noncomputable section

/-- A call must work on the vertex types of induced subgraphs as well
as the original vertex type. -/
abbrev Call := ∀ {V : Type} [Fintype V] [DecidableEq V],
  (V → V → Prop) → Finset V → ℕ → Run V

def Good (f : Call) (c : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → V → Prop) (W : Finset V)
    (b : ℕ), W.Nonempty →
    (f G W b).out = (measuredCall G W b).out ∧
    (f G W b).work ≤ c * (measuredCall G W b).work

variable {V : Type} {f : Call} {c : ℕ}

private def Matches (c : ℕ) (x y : Run V) :=
  x.out = y.out ∧ x.work ≤ c * y.work

private theorem scaled_add {x y u v : ℕ} (h : x ≤ c*y) (g : u ≤ c*v) :
    x+u ≤ c*(y+v) := by
  rw [mul_add]
  exact Nat.add_le_add h g

private theorem unchanged (hc : 1 ≤ c) (n : ℕ) : n ≤ c*n := Nat.le_mul_of_pos_left _ hc

/-- Stop on the first success and charge only the attempted guesses. -/
private def trial {α : Type} (g : α → Run V) : List α → Run V
  | [] => ⟨none,0⟩
  | a :: L =>
    let x := g a
    match x.out with
    | some _ => x
    | none =>
      let y := trial g L
      ⟨y.out,x.work + y.work⟩

private theorem trial_matches {α : Type} {g h : α → Run V}
    (he : ∀ i, Matches c (g i) (h i)) (L : List α) :
    Matches c (trial g L) (trial h L) := by
  induction L with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons i L ih =>
    have hh := he i
    cases e : (g i).out with
    | some X =>
      simp only [trial,← hh.1,e]
      exact hh
    | none =>
      simp only [trial,← hh.1,e]
      exact ⟨ih.1,scaled_add hh.2 ih.2⟩

section Ordered
variable [Fintype V] [LinearOrder V]

/-- The only substitution occurs after removing the guessed intersection.
An empty remaining terminal set avoids the disjoint call. -/
def guess (f : Call) (G : V → V → Prop) (W : Finset V) (k : ℕ) (I : Finset V) : Run V :=
  let n := Fintype.card V + arcCount G
  if I.card ≤ k then
    if W \ I = ∅ then ⟨some I,n⟩
    else
      let r := f (remove G I) (W \ I) (k-I.card)
      ⟨r.out.map (I ∪ ·), r.work + n⟩
  else ⟨none,n⟩

private theorem guess_matches (hc : 1 ≤ c) (hf : Good f c)
    (G : V → V → Prop) (W : Finset V) (k : ℕ) (I : Finset V) :
    Matches c (guess f G W k I) (measuredBranch G W k I) := by
  simp only [guess,measuredBranch]
  split
  · split
    · exact ⟨rfl,unchanged hc _⟩
    next hn =>
      have h := hf (remove G I) (W \ I) (k-I.card) (nonempty_iff_ne_empty.mpr hn)
      exact ⟨congrArg (Option.map (I ∪ ·)) h.1, scaled_add h.2 (unchanged hc _)⟩
  · exact ⟨rfl,unchanged hc _⟩

private theorem compress_eq_trial (G : V → V → Prop) (W : Finset V) (k : ℕ) :
    measuredCompress G W k = trial (measuredBranch G W k) (guesses W) := by
  unfold measuredCompress
  generalize guesses W = L
  induction L with
  | nil => rfl
  | cons _ _ ih =>
    rw [trial,← ih]
    rfl

def tryGuesses (f : Call) (G : V → V → Prop) (W : Finset V) (k : ℕ) : Run V :=
  trial (guess f G W k) (guesses W)

private theorem guesses_match (hc : 1 ≤ c) (hf : Good f c)
    (G : V → V → Prop) (W : Finset V) (k : ℕ) :
    Matches c (tryGuesses f G W k) (measuredCompress G W k) := by
  rw [compress_eq_trial]
  exact trial_matches (guess_matches hc hf G W k) _

def restoreVertex (f : Call) (G : V → V → Prop) (k : ℕ) (v : V) (X : Finset V) : Run V :=
  let n := Fintype.card V + arcCount G
  if (insert v X).card ≤ k then ⟨some (insert v X),n⟩
  else
    let r := tryGuesses f G (insert v X) k
    ⟨r.out,n + r.work⟩

private theorem restore_matches (hc : 1 ≤ c) (hf : Good f c)
    (G : V → V → Prop) (k : ℕ) (v : V) (X : Finset V) :
    Matches c (restoreVertex f G k v X) (measuredRestore G k v X) := by
  simp only [restoreVertex,measuredRestore]
  split
  · exact ⟨rfl,unchanged hc _⟩
  · have h := guesses_match hc hf G (insert v X) k
    exact ⟨h.1,scaled_add (unchanged hc _) h.2⟩

def insertVertices (f : Call) (k : ℕ) (G : V → V → Prop) : List V → Run V
  | [] => ⟨some ∅,0⟩
  | v :: L =>
    let r := insertVertices f k (remove G {v}) L
    match r.out with
    | none => r
    | some X =>
      let s := restoreVertex f G k v X
      ⟨s.out,r.work+s.work⟩

private theorem insert_matches (hc : 1 ≤ c) (hf : Good f c)
    (k : ℕ) (G : V → V → Prop) (L : List V) :
    Matches c (insertVertices f k G L) (measuredInsert k G L) := by
  induction L generalizing G with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons v L ih =>
    have h := ih (remove G {v})
    cases e : (insertVertices f k (remove G {v}) L).out with
    | none =>
      simp only [insertVertices,measuredInsert,← h.1,e]
      exact h
    | some X =>
      simp only [insertVertices,measuredInsert,← h.1,e]
      have hs := restore_matches hc hf G k v X
      exact ⟨hs.1,scaled_add h.2 hs.2⟩

def budgets (f : Call) (G : V → V → Prop) (L : List V) : ℕ → Run V
  | 0 =>
    let s := insertVertices f 0 G L
    ⟨s.out,2*(Fintype.card V + arcCount G) + s.work⟩
  | k+1 =>
    let r := budgets f G L k
    match r.out with
    | some _ => r
    | none =>
      let s := insertVertices f (k+1) G L
      ⟨s.out,r.work + 2*(Fintype.card V + arcCount G) + s.work⟩

private theorem budgets_match (hc : 1 ≤ c) (hf : Good f c)
    (G : V → V → Prop) (L : List V) (k : ℕ) :
    Matches c (budgets f G L k) (measuredLeast G L k) := by
  induction k with
  | zero =>
    have h := insert_matches hc hf 0 G L
    exact ⟨h.1,scaled_add (unchanged hc _) h.2⟩
  | succ k ih =>
    cases e : (budgets f G L k).out with
    | some X =>
      simp only [budgets,measuredLeast,← ih.1,e]
      exact ih
    | none =>
      simp only [budgets,measuredLeast,← ih.1,e]
      have h := insert_matches hc hf (k+1) G L
      exact ⟨h.1,scaled_add (scaled_add ih.2 (unchanged hc _)) h.2⟩

end Ordered

/-- Use the same lifted order as measuredOracle, so the lists of
vertices and guesses agree even when multiple solutions exist. -/
def knownSet (f : Call) [Fintype V] : KnownOracle V :=
  letI := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  fun G W k =>
    if W = ∅ then ⟨some ∅,0⟩
    else budgets f G (W.sort (· ≤ ·)) k

theorem knownSet_spec [Fintype V] (hc : 1 ≤ c) (hf : Good f c)
    (G : V → V → Prop) (W : Finset V) (k : ℕ) :
    (knownSet f G W k).out = (measuredOracle G W k).out ∧
    (knownSet f G W k).work ≤ c * (measuredOracle G W k).work := by
  let ord := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  unfold knownSet measuredOracle
  split
  · exact ⟨rfl,Nat.zero_le _⟩
  · exact budgets_match hc hf G (W.sort (· ≤ ·)) k

variable {q : Graph.{0}}

/-- Both recursive calls must succeed before compression is attempted. -/
def join (f : Call) (k : ℕ) (p : Plan q) (l : Run p.left.V) (r : Run p.right.V) : Run q.V :=
  match l.out, r.out with
  | some Y, some Z =>
    knownSet f q.G (p.S ∪ promote p.A Y ∪ promote p.B Z) k
  | _,_ => ⟨none,0⟩

private theorem join_matches (hc : 1 ≤ c) (hf : Good f c) (k : ℕ) (p : Plan q)
    {l l' : Run p.left.V} {r r' : Run p.right.V}
    (hl : Matches c l l') (hr : Matches c r r') :
    Matches c (join f k p l r) (recombine k p l' r') := by
  unfold join recombine
  rw [hl.1,hr.1]
  cases l'.out <;> cases r'.out
  · exact ⟨rfl,Nat.zero_le _⟩
  · exact ⟨rfl,Nat.zero_le _⟩
  · exact ⟨rfl,Nat.zero_le _⟩
  · rename_i Y Z
    exact knownSet_spec hc hf q.G (p.S ∪ promote p.A Y ∪ promote p.B Z) k

/-- The decomposition, fuel and subproblem budgets are unchanged.
We add the two child charges even when one child fails. -/
def search (f : Call) : ℕ → (q : Graph.{0}) → ℕ → Run q.V
  | 0, _, _ => ⟨none,0⟩
  | t+1, q, k =>
    if q.size = 0 then ⟨some ∅,0⟩ else
    let z := meteredSplit q k
    match z.1 with
    | none => ⟨none,z.2⟩
    | some p =>
      let l := search f t p.left p.budget
      let r := search f t p.right p.budget
      let ans := join f k p l r
      ⟨ans.out,z.2 + l.work + r.work + ans.work⟩

private theorem search_matches (hc : 1 ≤ c) (hf : Good f c)
    (t : ℕ) (q : Graph.{0}) (k : ℕ) :
    Matches c (search f t q k) (measuredSearch t q k) := by
  induction t generalizing q k with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ t ih =>
    rw [search,measuredSearch]
    split
    · exact ⟨rfl,Nat.zero_le _⟩
    dsimp only
    cases (meteredSplit q k).1 with
    | none => exact ⟨rfl,unchanged hc _⟩
    | some p =>
      have hl := ih p.left p.budget
      have hr := ih p.right p.budget
      have ha := join_matches hc hf k p hl hr
      exact ⟨ha.1,scaled_add (scaled_add (scaled_add (unchanged hc _) hl.2) hr.2) ha.2⟩

def solve (f : Call) {V : Type} [Fintype V] (G : V → V → Prop) (k : ℕ) : Run V :=
  let q : Graph.{0} := ⟨V,inferInstance,G⟩
  search f (q.size+k+1) q k

/-- A uniform comparison on nonempty disjoint calls suffices for the
whole algorithm, with the same factor for every recursion depth. -/
theorem solve_spec {f : Call} {c : ℕ} (hc : 1 ≤ c) (hf : Good f c)
    {V : Type} [Fintype V] (G : V → V → Prop) (k : ℕ) :
    (solve f G k).out = (dfvs G k).out ∧
    (solve f G k).work ≤ c * (dfvs G k).work := by
  let q : Graph.{0} := ⟨V,inferInstance,G⟩
  exact search_matches hc hf (q.size+k+1) q k

end
end DFVS.RamLift
