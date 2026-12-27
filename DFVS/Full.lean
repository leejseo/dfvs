import DFVS.SplitCost
import DFVS.Visits
import DFVS.Measured

/-! Replace uniform charges by the measured disjoint search at every merge.
The inductive comparison is between two executions on identical subgraphs.
The actual branch used depends on both recursive results. -/
namespace DFVS.Recursive
open Finset Compression
open scoped Classical
noncomputable section
universe u
variable {q : Graph.{u}} {k a : ℕ}

def Tracks {V : Type*} (r s : Run V) := r.out = s.out ∧ r.work ≤ 128*s.work

def recombine (k : ℕ) (p : Plan q) (l : Run p.left.V) (r : Run p.right.V) : Run q.V :=
  match l.out, r.out with
  | some Y, some Z =>
    let z := measuredOracle q.G (p.S ∪ promote p.A Y ∪ promote p.B Z) k
    ⟨z.out,64*z.work⟩
  | _,_ => ⟨none,0⟩

theorem recombine_tracks (ha : 1 ≤ a) (p : Plan q)
    {l l' : Run p.left.V} {r r' : Run p.right.V}
    (hl : Tracks l l') (hr : Tracks r r') :
    Tracks (recombine k p l r) (merge a 34 k p l' r') := by
  unfold recombine merge
  rw [hl.1,hr.1]
  cases l'.out <;> cases r'.out
  · exact ⟨rfl,Nat.zero_le _⟩
  · exact ⟨rfl,Nat.zero_le _⟩
  · exact ⟨rfl,Nat.zero_le _⟩
  · rename_i Y Z
    obtain ⟨he,ht⟩ := measuredOracle_spec ha q.G (p.S ∪ promote p.A Y ∪ promote p.B Z) k
    exact ⟨he,Nat.mul_le_mul (by decide) ht⟩

def measuredSearch :
    ℕ → (q : Graph.{u}) → ℕ → Run q.V
  | 0, _, _ => ⟨none,0⟩
  | t+1, q, k =>
    if q.size = 0 then ⟨some ∅,0⟩ else
    let z := meteredSplit q k
    match z.1 with
    | none => ⟨none,z.2⟩
    | some p =>
      let l := measuredSearch t p.left p.budget
      let r := measuredSearch t p.right p.budget
      let ans := recombine k p l r
      ⟨ans.out,z.2 + l.work + r.work + ans.work⟩

theorem measuredSearch_tracks (ha : 1 ≤ a)
    (t : ℕ) (q : Graph.{u}) (k : ℕ) :
    Tracks (measuredSearch t q k) (search (splitWith residualSelect) a 34 t q k) := by
  induction t generalizing q k with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ t ih =>
    rw [measuredSearch,search]
    split
    · exact ⟨rfl,Nat.zero_le _⟩
    rw [meteredSplit_spec]
    dsimp only
    cases splitWith residualSelect q k with
    | none => exact ⟨rfl,splitCost_le _ _⟩
    | some p =>
      have hl := ih p.left p.budget
      have hr := ih p.right p.budget
      have hz := recombine_tracks (k := k) ha p hl hr
      refine ⟨hz.1,?_⟩
      dsimp only
      rw [mul_add,mul_add,mul_add]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (splitCost_le q k) hl.2) hr.2) hz.2

def algorithm (q : Graph.{u}) (k : ℕ) : Run q.V :=
  measuredSearch (q.size+k+1) q k

theorem algorithm_spec (ha : 1 ≤ a) (q : Graph.{u}) (k : ℕ) :
    Minimum q.G k (algorithm q k) ∧
      (algorithm q k).work ≤ fullTime a (a+2*34+7+7) k (Fintype.card q.V) (arcCount q.G) := by
  have h : Tracks (algorithm q k) (solve (splitWith residualSelect) a 34 q k) :=
    measuredSearch_tracks ha _ _ _
  obtain ⟨hm,ht⟩ := solve_spec (split_structural residualBalanced) a 34 q k
  refine ⟨?_,(h.2.trans (Nat.mul_le_mul_left 128 ht)).trans ?_⟩
  · unfold Minimum Correct
    rw [h.1]
    exact hm
  · unfold fullTime
    rw [← mul_assoc,show (128:ℕ) = 2^7 by decide,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by
      rw [Nat.add_mul (a+2*34+7)]
      omega))

end
end DFVS.Recursive
