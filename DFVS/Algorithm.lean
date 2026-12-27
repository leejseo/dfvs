import DFVS.Cycle
import DFVS.Traversal
import DFVS.Compression
import DFVS.Pool

/-! Algorithm 1. Thread (C,U) through the children from right to left.
Intermediate consistency checks can be delayed to the final check.
The inputs of run contain no sweep. -/

namespace DFVS
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : V → V → Prop} {W : Finset V} {b h : ℕ}

namespace Profile
variable (p : Profile h b)

def select (G : V → V → Prop) (W : Finset V) (i a : ℕ)
    (A L : Finset V) (x : St V) (q : p.Split i a) : ℕ → Finset V :=
  let S := if a = 1 then x.2 ∩ A
    else pick (fastCandidate G W x.1 L (x.2 ∩ A) (p.budgetAt i a) (p.sizeAt i a)) q.1.val
  part S a q.2

def solve (G : V → V → Prop) (W : Finset V) (q : p.Ticket) :
    ℕ → ℕ → Finset V → St V → St V
  | 0, j, L, x => p.leaf G W q.2.1 j L x
  | i+1, a, L, x =>
    if hi : i ∈ range (levels p.H) then
      if ha : a ∈ starts p.H p.r (i+1) then
        let parts := p.select G W i a (p.masks W q.1 i) L x (q.2.2 ⟨i,hi⟩ ⟨a,ha⟩)
        let c := stop p.H p.r (i+1) a
        walk p.H p.r i a (fun j => solve G W q i j (parts j)) (c+1-a) c x
      else x
    else x

def run (G : V → V → Prop) (W : Finset V) (q : p.Ticket) : St V :=
  p.solve G W q (levels p.H) 1 W (∅,W)

end Profile

namespace Sweep
variable (s : Sweep G W b)

def Needed (i a : ℕ) : Prop := i = 0 ∨ a ≠ 1

def GoodSplit (i a : ℕ) (q : s.profile.Split i a) : Prop :=
  ∀ L, (a ≠ 1 → L = layer W s.ρ a) →
    ∀ j ∈ starts s.H s.profile.r i, j ∈ Icc a (stop s.H s.profile.r (i+1) a) →
      Needed i j →
        s.profile.select G W i a (s.sparse s.profile.r i) L
          (s.state (stop s.H s.profile.r (i+1) a)) q j = layer W s.ρ j

theorem split_exists {i a : ℕ} (ha : a ∈ starts s.H s.profile.r (i+1)) :
    ∃ q, s.GoodSplit i a q := by
  let r := s.profile.r
  let c := stop s.H r (i+1) a
  let A := s.sparse r i
  let U := active W s.ρ c
  let B := block W s.ρ a c ∩ A
  let Z := s.C (a-1) \ s.C c
  have h1 := (mem_starts.mp ha).1
  have hac : a ≤ c := (stop_bounds ha).1
  have hc : c ≤ s.H := (stop_bounds ha).2
  have hw : B.card = s.profile.sizeAt i a := s.sparse_count r i a c
  have hz : Z.card = s.profile.budgetAt i a := (s.deletion_sum h1 hac hc).symm
  have hidx : ∃ k : Fin (s.profile.optionsAt i a), ∀ L, (a ≠ 1 → L = layer W s.ρ a) →
      (if a = 1 then U ∩ A
       else pick (candidate G W (s.C c) L (U ∩ A) (s.profile.budgetAt i a)
         (s.profile.sizeAt i a)) k.val) = B := by
    by_cases ha' : a = 1
    · refine ⟨⟨0,by simp [Profile.optionsAt,ha']⟩,fun _ _ => ?_⟩
      rw [if_pos ha']
      have eb : block W s.ρ a c = U := by
        ext v
        rw [mem_block,mem_active,ha']
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,s.positive v h.1,h.2⟩⟩
      exact congrArg (· ∩ A) eb.symm
    have he : Reach G (s.C c ∪ Z) (layer W s.ρ a) ∩ (U ∩ A) = B := by
      rw [← inter_assoc]
      exact s.recover h1 hac hc A
    have hd : Disjoint Z W :=
      s.disjoint.mono_left (sdiff_subset.trans (s.anti (Nat.zero_le _)))
    have hs : 0 < s.profile.sizeAt i a := levelS_pos ha ha' s.profile.pos
    have hm := mem_candidate (filter_subset (fun v => s.ρ v = a) W)
      (show U ∩ A ⊆ W from inter_subset_left.trans (filter_subset _ _))
      hd hz.le ((congrArg card he).trans hw)
    have hp : 0 < s.profile.budgetAt i a + s.profile.sizeAt i a := by omega
    obtain ⟨k,hk⟩ := pick_exists (n := s.profile.optionsAt i a) hm
      (by rw [Profile.optionsAt,if_neg ha']; exact le_min card_candidate (card_candidate_sharp hp))
    refine ⟨k,fun L hL => ?_⟩
    rw [if_neg ha',hL ha']
    exact hk.trans he
  obtain ⟨k,hk⟩ := hidx
  have len : c + 1 - a ≤ period (i+1) := stop_length ha
  obtain ⟨f,hf⟩ := part_exists (a := a) (m := period (i+1)) s.ρ hw (by
    intro v hv
    obtain ⟨_,hl,hu⟩ := mem_block.mp (mem_inter.mp hv).1
    omega)
  refine ⟨(k,f),?_⟩
  intro L hL j hj hjc need
  change part (if a = 1 then U ∩ A else pick
    (fastCandidate G W (s.C c) L (U ∩ A) (s.profile.budgetAt i a) (s.profile.sizeAt i a)) k.val) a f j = _
  rw [fastCandidate_eq,hk L hL,hf]
  have hr : j % period i = r % period i := by
    rcases need with h|h
    · simp [h, Nat.mod_one]
    exact ((mem_starts.mp hj).2.2.resolve_left h).2
  ext v
  rw [mem_filter,mem_layer]
  refine ⟨fun h => ⟨(mem_block.mp (mem_inter.mp h.1).1).1,h.2⟩,?_⟩
  rintro ⟨hv,hj'⟩
  exact ⟨mem_inter.mpr ⟨mem_block.mpr ⟨hv,by rw [hj']; exact mem_Icc.mp hjc⟩,
    mem_filter.mpr ⟨hv,by rw [hj']; exact hr⟩⟩,hj'⟩

structure Faithful (q : s.profile.Ticket) : Prop where
  masks : ∀ i, i < levels s.H → s.profile.masks W q.1 i = s.sparse s.profile.r i
  cuts : ∀ j ∈ Icc 1 s.H,
    s.profile.leaf G W q.2.1 j (layer W s.ρ j) (s.state j) = s.state (j-1)
  splits : ∀ i a, s.GoodSplit i.val a.val (q.2.2 i a)

theorem faithful_exists : ∃ q, s.Faithful q := by
  obtain ⟨qm,hm⟩ := s.masks_exist
  obtain ⟨qc,hc⟩ := s.cuts_exist
  let plan : s.profile.Plan := fun _ a => (s.split_exists a.2).choose
  exact ⟨(qm,qc,plan),hm,hc,fun _ a => (s.split_exists a.2).choose_spec⟩

/-- Completeness invariant of Solve, including the first-child exception. -/
theorem solve_correct {q : s.profile.Ticket} (hq : s.Faithful q) {i a : ℕ}
    (hi : i ≤ levels s.H) (ha : a ∈ starts s.H s.profile.r i)
    {L : Finset V} (hL : Needed i a → L = layer W s.ρ a) :
    s.profile.solve G W q i a L (s.state (stop s.H s.profile.r i a)) = s.state (a-1) := by
  induction i generalizing a L with
  | zero =>
    rw [Profile.solve,stop_zero ha,hL (.inl rfl)]
    rw [starts_zero] at ha
    exact hq.cuts a ha
  | succ i ih =>
    have hir : i ∈ range (levels s.profile.H) := mem_range.mpr hi
    have har : a ∈ starts s.profile.H s.profile.r (i+1) := ha
    rw [Profile.solve,dif_pos hir,dif_pos har,hq.masks i hi]
    have hj := starts_nested (Nat.le_succ i) ha
    have he := stop_bounds ha
    apply walk_correct s.state hj he.2 _ _ le_rfl (he.1.trans (Nat.le_succ _))
    intro j hj' hjc
    refine ⟨interval_nested (Nat.le_succ i) ha hj' hjc,ih (by omega) hj' ?_⟩
    exact hq.splits ⟨i,hir⟩ ⟨a,har⟩ L (fun h => hL (.inr h)) j hj' hjc

theorem run_correct (hne : W.Nonempty) : ∃ q, s.profile.run G W q = (s.C 0,∅) := by
  obtain ⟨v,hv⟩ := hne
  have h1 := (s.positive v hv).trans (s.bounded v hv)
  have init : s.state s.H = (∅,W) := by
    unfold state
    rw [s.start]
    exact Prod.ext rfl (filter_eq_self.mpr s.bounded)
  have final : s.state 0 = (s.C 0,∅) := by
    refine Prod.ext rfl ?_
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨hw,he⟩ := mem_active.mp hv
    exact Nat.not_le_of_lt (s.positive v hw) he
  have root : Needed (levels s.H) 1 → W = layer W s.ρ 1 := by
    rintro (he|h)
    · have hh := le_period_levels s.H
      rw [he,period_zero] at hh
      exact (filter_eq_self.mpr fun u hu =>
        le_antisymm ((s.bounded u hu).trans hh) (s.positive u hu)).symm
    exact (h rfl).elim
  obtain ⟨q,hq⟩ := s.faithful_exists
  have e := s.solve_correct hq le_rfl (one_mem_starts h1 _ _) root
  rw [stop_root h1,init,show 1-1 = (0:ℕ) by rfl,final] at e
  exact ⟨q,e⟩

end Sweep

def output (G : V → V → Prop) (W : Finset V) (b : ℕ) (q : Branch W.card b) :=
  q.1.run G W q.2

def accept (G : V → V → Prop) (W : Finset V) (b : ℕ) (x : Profile.St V) : Prop :=
  x.2 = ∅ ∧ x.1.card ≤ b ∧ Disjoint x.1 W ∧ FVS G x.1

/-- Decide the final check by the SCC test and finite set comparisons. -/
instance decideAccept (G : V → V → Prop) (W : Finset V) (b : ℕ) (x : Profile.St V) :
    Decidable (accept G W b x) := by
  unfold accept
  infer_instance

def results (G : V → V → Prop) (W : Finset V) (b : ℕ) : Finset (Finset V) :=
  let states := univ.image (output G W b)
  (states.filter (accept G W b)).image Prod.fst

theorem results_sound {X : Finset V} (hx : X ∈ results G W b) :
    X.card ≤ b ∧ Disjoint X W ∧ FVS G X := by
  obtain ⟨x,hm,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hm).2.2

theorem results_complete (hw : FVS G W) (hne : W.Nonempty)
    {X : Finset V} (hb : X.card ≤ b) (hd : Disjoint X W) (hx : FVS G X) :
    (results G W b).Nonempty := by
  obtain ⟨s⟩ := sweep_exists hw hx hd hb
  obtain ⟨q,hq⟩ := s.run_correct hne
  refine ⟨s.C 0,mem_image.mpr ⟨(s.C 0,∅),mem_filter.mpr ⟨?_,rfl,s.budget,s.disjoint,s.fvs⟩,rfl⟩⟩
  exact mem_image.mpr ⟨⟨s.profile,q⟩,mem_univ _,hq⟩


/-- Exhaustive deterministic scan with the enumeration of tickets fixed. -/
def disjointSolver : Compression.Solver V := fun G W b =>
  let xs := (univ : Finset (Branch W.card b)).toList.map (output G W b)
  (xs.find? fun x => decide (accept G W b x)).map Prod.fst

theorem disjoint_correct : Compression.DisjointCorrect (disjointSolver (V := V)) := by
  intro G W b hw hne
  constructor
  · intro X hx
    obtain ⟨x,hfound,rfl⟩ := Option.map_eq_some_iff.mp hx
    have he := List.find?_some hfound
    exact (of_decide_eq_true he).2
  · intro hf X hb hd hx
    obtain ⟨s⟩ := sweep_exists hw hx hd hb
    obtain ⟨q,hq⟩ := s.run_correct hne
    have hn := List.find?_eq_none.mp (Option.map_eq_none_iff.mp hf)
    have hm : (s.C 0,∅) ∈ (univ : Finset (Branch W.card b)).toList.map (output G W b) :=
      List.mem_map.mpr ⟨⟨s.profile,q⟩,mem_toList.mpr (mem_univ _),hq⟩
    exact hn _ hm (decide_eq_true (show accept G W b (s.C 0,∅) from
      ⟨rfl,s.budget,s.disjoint,s.fvs⟩))

end
end DFVS
