import DFVS.Candidate
import DFVS.Branching
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Consequences of the trace bound and the tight singleton example, Appendix A

A tree of depth d+1 consists of two disjoint copies of a tree of depth d,
joined to a new root through two fresh gate vertices. To expose one leaf,
delete the opposite gate, then recurse in the chosen copy. The root and all
leaves are protected throughout.
-/
namespace DFVS
open Finset

/-- The logarithmic version of Theorem 11 with an explicit constant.
Natural-number division and binary logarithm both round down. -/
theorem card_candidate_log {V : Type*} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} {W C S T : Finset V} {d s : ℕ} (hs : 0 < s) :
    (candidate G W C S T d s).card ≤ 2^(d + 7*s*Nat.log2 (2*(d+s)/s)) :=
  (card_candidate_sharp (by omega)).trans (sharp_log_factor d s hs)

namespace Tree

inductive Node (V : Type) where
  | root
  | gate (i : Bool)
  | copy (i : Bool) (v : V)
  deriving DecidableEq, Fintype

open Node

variable {V : Type} [Fintype V] [DecidableEq V] {G : V → V → Prop} {r : V}
  {T Z : Finset V} {i : Bool} {u v : V}

def edge (G : V → V → Prop) (r : V) : Node V → Node V → Prop
  | root, gate _ => True
  | gate i, copy j v => i = j ∧ v = r
  | copy i u, copy j v => i = j ∧ G u v
  | _, _ => False

def leaves (T : Finset V) : Finset (Node V) :=
  (univ ×ˢ T).image fun p : Bool × V => copy p.1 p.2

def prune (i : Bool) (Z : Finset V) : Finset (Node V) :=
  insert (gate (!i)) (Z.image (copy i))

omit [Fintype V] in
theorem card_leaves (T : Finset V) : (leaves T).card = 2*T.card := by
  unfold leaves
  rw [card_image_of_injective, card_product, card_univ, Fintype.card_bool]
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  simp only [Node.copy.injEq] at h
  exact Prod.ext h.1 h.2

omit [Fintype V] in
theorem mem_leaves {x : Node V} : x ∈ leaves T ↔ ∃ i, ∃ v ∈ T, copy i v = x := by
  simp [leaves]

omit [Fintype V] in
theorem card_prune (i : Bool) (Z : Finset V) : (prune i Z).card = Z.card + 1 := by
  unfold prune
  rw [card_insert_of_notMem (by simp), card_image_of_injective]
  intro u v h
  exact (Node.copy.inj h).2

omit [Fintype V] in
theorem prune_protected (hZ : Disjoint Z ({r} ∪ T)) (i : Bool) :
    Disjoint (prune i Z) ({root} ∪ leaves T) := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases mem_insert.mp hx with rfl | hx
  · simp [mem_leaves] at hy
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have hvt : v ∈ T := by simpa [mem_leaves] using hy
    exact disjoint_left.mp hZ hv (mem_union_right _ hvt)

omit [Fintype V] in
@[simp] theorem mem_prune : copy i v ∈ prune i Z ↔ v ∈ Z := by simp [prune]

omit [Fintype V] in
private theorem lift_pos (hp : Pos G Z u v) :
    Pos (edge G r) (prune i Z) (copy i u) (copy i v) := by
  induction hp with
  | single e =>
    exact .single ⟨mt mem_prune.mp e.1, ⟨rfl,e.2.1⟩, mt mem_prune.mp e.2.2⟩
  | tail _ e ih =>
    exact .tail ih ⟨mt mem_prune.mp e.1, ⟨rfl,e.2.1⟩, mt mem_prune.mp e.2.2⟩

private theorem reach_copy (hv : v ∈ Reach G Z {r}) :
    copy i v ∈ Reach (edge G r) (prune i Z) {root} := by
  obtain ⟨hv,u,hu,hp⟩ := mem_Reach.mp hv
  have hu := mem_singleton.mp hu
  subst u
  have hr : r ∉ Z := hp.elim (fun he => he.symm ▸ hv) Pos.left
  have hg : gate i ∉ prune i Z := by simp [prune]
  have hstart : Pos (edge G r) (prune i Z) root (gate i) :=
    .single ⟨by simp [prune], trivial, hg⟩
  have hchild : Pos (edge G r) (prune i Z) root (copy i r) :=
    .tail hstart ⟨hg, ⟨rfl,rfl⟩, mt mem_prune.mp hr⟩
  refine mem_Reach.mpr ⟨mt mem_prune.mp hv,root,mem_singleton_self _,.inr ?_⟩
  exact hp.elim (fun he => he ▸ hchild) (fun h => hchild.trans (lift_pos h))

private def live (G : V → V → Prop) (r : V) (Z : Finset V) (i : Bool) : Node V → Prop
  | root => True
  | gate j => j = i
  | copy j v => j = i ∧ v ∈ Reach G Z {r}

private theorem live_step {x y : Node V} (hx : live G r Z i x)
    (he : edge G r x y) (hy : y ∉ prune i Z) : live G r Z i y := by
  cases x <;> cases y <;> simp only [edge,live] at hx he ⊢ <;> try contradiction
  · simpa [prune,Bool.not_eq_not] using hy
  · obtain ⟨rfl,rfl⟩ := he
    subst i
    exact ⟨rfl,mem_Reach.mpr ⟨mt mem_prune.mpr hy,_,mem_singleton_self _,.inl rfl⟩⟩
  · obtain ⟨rfl,h⟩ := he
    obtain ⟨rfl,hr⟩ := hx
    obtain ⟨hu,u,hum,hp⟩ := mem_Reach.mp hr
    have hnot := mt mem_prune.mpr hy
    refine ⟨rfl,mem_Reach.mpr ⟨hnot,u,hum,.inr ?_⟩⟩
    rcases hp with rfl|p
    · exact .single ⟨hu,h,hnot⟩
    · exact .tail p ⟨hu,h,hnot⟩

private theorem live_reach {x : Node V} (hx : x ∈ Reach (edge G r) (prune i Z) {root}) :
    live G r Z i x := by
  obtain ⟨-,u,hu,hp⟩ := mem_Reach.mp hx
  have he := mem_singleton.mp hu
  clear hx
  subst u
  rcases hp with rfl | hp
  · exact trivial
  induction hp with
  | single e => exact live_step (x := root) trivial e.2.1 e.2.2
  | tail _ e ih => exact live_step ih e.2.1 e.2.2

theorem isolate (h : Reach G Z {r} ∩ T = {v}) (i : Bool) :
    Reach (edge G r) (prune i Z) {root} ∩ leaves T = {copy i v} := by
  ext x
  constructor
  · intro hx
    obtain ⟨hr,ht⟩ := mem_inter.mp hx
    obtain ⟨j,u,hu,rfl⟩ := mem_leaves.mp ht
    obtain ⟨he,hreach⟩ := live_reach hr
    have hv : u ∈ Reach G Z {r} ∩ T := mem_inter.mpr ⟨hreach,hu⟩
    rw [h,mem_singleton] at hv
    rw [he,hv]
    exact mem_singleton_self _
  · intro hx
    have hv : v ∈ Reach G Z {r} ∩ T := h.symm ▸ mem_singleton_self _
    obtain ⟨hr,ht⟩ := mem_inter.mp hv
    rw [mem_singleton.mp hx]
    exact mem_inter.mpr ⟨reach_copy hr,mem_leaves.mpr ⟨i,v,ht,rfl⟩⟩

end Tree

/-- For each deletion budget there is a finite digraph with one protected
source and 2^d protected targets, each realizable as the only reachable target. -/
theorem singleton_lower (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : V → V → Prop) (r : V) (T : Finset V),
      T.card = 2^d ∧ ∀ t ∈ T, ∃ Z : Finset V,
        Z.card = d ∧ Disjoint Z ({r} ∪ T) ∧ Reach G Z {r} ∩ T = {t} := by
  induction d with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,fun _ _ => False,(),{()},by simp,?_⟩
    intro t _
    refine ⟨∅,rfl,by simp,?_⟩
    ext x
    simp
  | succ d ih =>
    obtain ⟨V,inst,dec,G,r,T,ht,h⟩ := ih
    refine ⟨Tree.Node V,inferInstance,inferInstance,Tree.edge G r,Tree.Node.root,Tree.leaves T,?_,?_⟩
    · rw [Tree.card_leaves,ht,pow_succ']
    intro x hx
    obtain ⟨i,v,hv,rfl⟩ := Tree.mem_leaves.mp hx
    obtain ⟨Z,hz,hd,hreach⟩ := h v hv
    exact ⟨Tree.prune i Z, by rw [Tree.card_prune,hz],
      Tree.prune_protected hd i,Tree.isolate hreach i⟩

/-- The actual family of Lemma 8 attains the singleton extremum. -/
theorem candidate_singleton_attained (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : V → V → Prop) (r : V) (T : Finset V),
      (candidate G ({r} ∪ T) ∅ {r} T d 1).card = 2^d := by
  obtain ⟨V,inst,dec,G,r,T,hcard,h⟩ := singleton_lower d
  refine ⟨V,inst,dec,G,r,T,?_⟩
  have he : candidate G ({r} ∪ T) ∅ {r} T d 1 = T.powersetCard 1 := by
    ext B
    refine ⟨fun hb => mem_powersetCard.mpr (candidate_spec hb), ?_⟩
    intro hb
    obtain ⟨hsub,hsize⟩ := mem_powersetCard.mp hb
    obtain ⟨v,rfl⟩ := card_eq_one.mp hsize
    obtain ⟨Z,hz,hd,he⟩ := h v (hsub (mem_singleton_self _))
    have he' : Reach G (∅ ∪ Z) {r} ∩ T = {v} := by rw [empty_union,he]
    rw [← he']
    exact mem_candidate subset_union_left subset_union_right hd hz.le (by rw [he',card_singleton])
  rw [he,card_powersetCard,Nat.choose_one_right,hcard]

/-- Appendix A, singleton remark as a maximum over all admissible instances. -/
theorem candidate_singleton_max (d : ℕ) :
    IsGreatest {m : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : V → V → Prop) (W S T : Finset V), S ⊆ W ∧ T ⊆ W ∧
        (candidate G W ∅ S T d 1).card = m} (2^d) := by
  constructor
  · obtain ⟨V,inst,dec,G,r,T,h⟩ := candidate_singleton_attained d
    exact ⟨V,inst,dec,G,{r} ∪ T,{r},T,subset_union_left,subset_union_right,h⟩
  · rintro m ⟨V,inst,dec,G,W,S,T,_,_,rfl⟩
    exact card_candidate_singleton

end DFVS
