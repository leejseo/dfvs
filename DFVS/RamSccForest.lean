import DFVS.RamSccMachine

/-!
# Time and finishing order of the explicit DFS stack

We use the suffix invariant from DFVS.SCC. Here the recursive proofs are
about segments of the single transition function. A segment can have
an arbitrary pending stack under it. Its duration includes the pop for
each first discovery and every row entry, even duplicate entries.
-/

namespace DFVS.RamScc
open Finset Function Relation
variable {N : Type*} {G : N → N → Prop} {A : N → List N}
  {s t u : Work N} {L R : List N} {x y : N} {k d e : ℕ}

def Ordered (G : N → N → Prop) : List N → Prop
  | [] => True
  | x :: L =>
    (∀ y, ReflTransGen (fun a b => G b a ∧ b ∈ x :: L) x y → ReflTransGen G x y) ∧
      Ordered G L

variable [Fintype N]

structure Good (G : N → N → Prop) (s : Work N) : Prop where
  closed : ∀ x ∈ s.out, ∀ y, G x y → y ∈ s.seen
  order : Ordered G s.out

def due (A : N → List N) (s : Work N) : ℕ := ∑ x ∈ s.seen, ((A x).length+1)

/-- Effect of consuming a list of entries R at a fixed label k. -/
structure Segment (G : N → N → Prop) (A : N → List N) (k : ℕ)
    (s : Work N) (R : List N) (t : Work N) (d : ℕ) : Prop where
  good : Good G t
  grows : s.seen ⊆ t.seen
  done : ∀ x ∈ R, x ∈ t.seen
  out : ∀ y, y ∈ t.out ↔ y ∈ s.out ∨ (y ∈ t.seen ∧ y ∉ s.seen)
  path : ∀ y ∈ t.seen, y ∉ s.seen → ∃ x ∈ R, ReflTransGen G x y
  old : ∀ y ∈ s.seen, t.tag y = s.tag y
  fresh : ∀ y ∈ t.seen, y ∉ s.seen → t.tag y = k
  size : t.out.length + s.seen.card = s.out.length + t.seen.card
  ticks : d + due A s = R.length + due A t

theorem Segment.cons (a : Segment G A k s [x] t d) (b : Segment G A k t R u e) :
    Segment G A k s (x :: R) u (e+d) := by
  refine ⟨b.good,Subset.trans a.grows b.grows,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact b.grows (a.done _ (by simp))
    exact b.done _ hy
  · intro y
    rw [b.out,a.out]
    have h₁ : y ∈ s.seen → y ∈ t.seen := fun h => a.grows h
    have h₂ : y ∈ t.seen → y ∈ u.seen := fun h => b.grows h
    tauto
  · intro y hy hn
    by_cases hm : y ∈ t.seen
    · obtain ⟨v,hv,hp⟩ := a.path y hm hn
      exact ⟨v,List.mem_cons.mpr (.inl (List.mem_singleton.mp hv)),hp⟩
    obtain ⟨v,hv,hp⟩ := b.path y hy hm
    exact ⟨v,List.mem_cons.mpr (.inr hv),hp⟩
  · intro y hy
    exact (b.old _ (a.grows hy)).trans (a.old _ hy)
  · intro y hy hn
    by_cases hm : y ∈ t.seen
    · exact (b.old _ hm).trans (a.fresh _ hm hn)
    exact b.fresh _ hy hm
  · have := a.size
    have := b.size
    omega
  · have ha := a.ticks
    have hb := b.ticks
    simp only [List.length_cons,List.length_nil] at ha ⊢
    omega

theorem Segment.empty (h : Good G s) : Segment G A k s [] s 0 := by
  exact ⟨h,Subset.rfl,by simp,by simp,by simp,by simp,fun _ ha hn => (hn ha).elim,
    rfl,rfl⟩

theorem Segment.skip (h : Good G s) (hx : x ∈ s.seen) : Segment G A k s [x] s 1 := by
  exact ⟨h,Subset.rfl,by simp [(mem_seen _ _).mp hx],by simp,fun _ ha hn => (hn ha).elim,
    by simp,fun _ ha hn => (hn ha).elim,rfl,rfl⟩

variable [DecidableEq N]

/-- The entry test and final pop cost one tick each. The child's
remaining ticks account for the whole row of x, with multiplicity. -/
theorem Segment.pop (hA : ∀ u v, v ∈ A u ↔ G u v)
    (h : Good G s) (hx : x ∉ s.seen)
    (a : Segment G A k (enter s k x) (A x) t d) :
    Segment G A k s [x] (leave t x) (d+1+1) := by
  have xt : x ∈ t.seen := a.grows (by simp)
  have hp (y : N) (hy : y ∈ t.seen) (hn : y ∉ s.seen) : ReflTransGen G x y := by
    by_cases he : y = x
    · subst y
      exact .refl
    obtain ⟨z,hz,p⟩ := a.path _ hy (by simp [he,hn])
    exact .head ((hA _ _).mp hz) p
  have ho (y : N) : y ∈ x :: t.out ↔ y ∈ s.out ∨ (y ∈ t.seen ∧ y ∉ s.seen) := by
    rw [List.mem_cons,a.out]
    by_cases he : y = x
    · subst y
      simp [xt,hx]
    simp [he]
    rfl
  refine ⟨⟨?_,?_⟩,?_,?_,ho,?_,?_,?_,?_,?_⟩
  · intro y hy z he
    rcases List.mem_cons.mp hy with rfl|hy
    · exact a.done _ ((hA _ _).mpr he)
    exact a.good.closed _ hy _ he
  · refine ⟨?_,a.good.order⟩
    intro y p
    suffices y ∈ t.seen ∧ y ∉ s.seen from hp y this.1 this.2
    induction p with
    | refl => exact ⟨xt,hx⟩
    | tail _ e ih =>
      exact ((ho _).mp e.2).resolve_left (fun m => ih.2 (h.closed _ m _ e.1))
  · intro y hy
    exact a.grows (by simp [hy])
  · simpa using xt
  · exact fun y hy hn => ⟨x,by simp,hp _ hy hn⟩
  · intro y hy
    have he : y ≠ x := fun he => hx (he ▸ hy)
    exact (a.old y (by simp [hy])).trans (update_of_ne he _ _)
  · intro y hy hn
    by_cases he : y = x
    · subst y
      exact (a.old x (by simp)).trans (update_self ..)
    exact a.fresh _ hy (by simp [he,hn])
  · have ha := a.size
    simp only [seen_enter,card_insert_of_notMem hx,seen_leave] at ha ⊢
    simp only [leave,enter,List.length_cons] at ha ⊢
    omega
  · have ha := a.ticks
    simp only [due,seen_enter,seen_leave,sum_insert hx,List.length_singleton] at ha ⊢
    omega

/-- Calls describes the part of the search between testing an entry
and resuming the caller. The test itself already belongs to the tick
which consumed the entry. Only verification uses the bound b on
unmarked vertices. -/
def Calls (G : N → N → Prop) (A : N → List N) (k b : ℕ) :=
  ∀ (s : Work N) (x : N) (L : List N) (S : List (N × List N)),
    Good G s → Fintype.card N ≤ s.seen.card + b →
    ∃ t d, Segment G A k s [x] t (d+1) ∧
      (step A)^[d] (test A x ⟨s,k+1,L,S⟩) = ⟨t,k+1,L,S⟩

theorem Calls.row {b : ℕ} (calls : Calls G A k b)
    (s : Work N) (x : N) (R L : List N) (S : List (N × List N))
    (h : Good G s) (hb : Fintype.card N ≤ s.seen.card + b) :
    ∃ t d, Segment G A k s R t d ∧
      (step A)^[d] ⟨s,k+1,L,(x,R)::S⟩ = ⟨t,k+1,L,(x,[])::S⟩ := by
  induction R generalizing s with
  | nil => exact ⟨s,0,.empty h,rfl⟩
  | cons y R ih =>
    obtain ⟨t,d,hd,ed⟩ := calls s y L ((x,R)::S) h hb
    obtain ⟨u,e,he,ee⟩ := ih t hd.good (hb.trans (Nat.add_le_add_right
      (card_le_card hd.grows) b))
    refine ⟨u,e+(d+1),hd.cons he,?_⟩
    rw [iterate_add_apply,iterate_succ_apply,step,ed,ee]

theorem calls (hA : ∀ u v, v ∈ A u ↔ G u v) (k b : ℕ) : Calls G A k b := by
  induction b with
  | zero =>
    intro s x L S h hb
    have hu : s.seen = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using hb)
    have hx : x ∈ s.seen := hu.symm ▸ mem_univ _
    exact ⟨s,0,.skip h hx,by simp [test,(mem_seen _ _).mp hx]⟩
  | succ b ih =>
    intro s x L S h hb
    by_cases hx : x ∈ s.seen
    · exact ⟨s,0,.skip h hx,by simp [test,(mem_seen _ _).mp hx]⟩
    have good : Good G (enter s k x) := by
      refine ⟨?_,h.order⟩
      intro y hy z e
      rw [seen_enter]
      exact mem_insert_of_mem (h.closed y hy z e)
    have bound : Fintype.card N ≤ (enter s k x).seen.card + b := by
      rw [seen_enter,card_insert_of_notMem hx]
      omega
    obtain ⟨t,d,hd,ed⟩ := ih.row _ x (A x) L S good bound
    refine ⟨leave t x,d+1,hd.pop hA h hx,?_⟩
    rw [iterate_succ_apply']
    have et : test A x ⟨s,k+1,L,S⟩ = ⟨enter s k x,k+1,L,(x,A x)::S⟩ := by
      simp [test,(mem_seen _ _).not.mp hx]
    rw [et,ed,step]

/-- One invariant serves both passes. P is the condition that the
initial roots had the finishing order of a search on the transpose.
Only the assertion about equal labels needs that condition. -/
structure Forest (G : N → N → Prop) (P : Prop) (k : ℕ) (s : Work N) (L : List N) : Prop where
  good : Good G s
  order : P → Ordered (swap G) L
  rest : ∀ y, y ∉ s.seen → y ∈ L
  full : ∀ y ∈ s.seen, y ∈ s.out
  size : s.out.length = s.seen.card
  small : ∀ y ∈ s.seen, s.tag y < k
  edge : ∀ y ∈ s.seen, ∀ z, G y z → z ∈ s.seen ∧ s.tag z ≤ s.tag y
  tied : P → ∀ y ∈ s.seen, ∀ z ∈ s.seen, s.tag y = s.tag z → ReflTransGen G y z

variable {P : Prop}

omit [DecidableEq N] in
theorem Forest.back (h : Forest G P k s (x :: L)) (ho : P)
    (path : ReflTransGen G x y) (hn : y ∉ s.seen) : ReflTransGen G y x := by
  have order := h.order ho
  rw [Ordered] at order
  apply reflTransGen_swap.mp
  apply order.1 y
  induction path with
  | refl => exact .refl
  | tail p e ih =>
    exact .tail (ih fun hm => hn (h.edge _ hm _ e).1) ⟨e,h.rest _ hn⟩

omit [DecidableEq N] in
theorem Forest.advance (h : Forest G P k s (x :: L)) (a : Segment G A k s [x] t d) :
    Forest G P (k+1) t L := by
  have hp (y : N) (hy : y ∈ t.seen) (hn : y ∉ s.seen) : ReflTransGen G x y := by
    obtain ⟨w,hw,p⟩ := a.path _ hy hn
    exact List.mem_singleton.mp hw ▸ p
  have hs (y : N) (hy : y ∈ t.seen) : t.tag y < k+1 := by
    by_cases hm : y ∈ s.seen
    · rw [a.old _ hm]
      exact Nat.lt_succ_of_lt (h.small _ hm)
    rw [a.fresh _ hy hm]
    exact Nat.lt_succ_self _
  refine ⟨a.good,?_,?_,?_,?_,hs,?_,?_⟩
  · intro ho
    have hr := h.order ho
    rw [Ordered] at hr
    exact hr.2
  · intro y hy
    rcases List.mem_cons.mp (h.rest _ fun hm => hy (a.grows hm)) with he|hm
    · exact (hy (a.done _ (by simp [he]))).elim
    exact hm
  · intro y hy
    apply (a.out y).mpr
    by_cases hm : y ∈ s.seen
    · exact .inl (h.full _ hm)
    exact .inr ⟨hy,hm⟩
  · have := h.size
    have := a.size
    omega
  · intro y hy z e
    by_cases hm : y ∈ s.seen
    · obtain ⟨hz,hle⟩ := h.edge _ hm _ e
      exact ⟨a.grows hz,by rw [a.old _ hz,a.old _ hm]; exact hle⟩
    have hz := a.good.closed y ((a.out y).mpr (.inr ⟨hy,hm⟩)) z e
    exact ⟨hz,by rw [a.fresh _ hy hm]; exact Nat.le_of_lt_succ (hs z hz)⟩
  · intro ho y hy z hz he
    by_cases h₁ : y ∈ s.seen <;> by_cases h₂ : z ∈ s.seen
    · rw [a.old _ h₁,a.old _ h₂] at he
      exact h.tied ho _ h₁ _ h₂ he
    · rw [a.old _ h₁,a.fresh _ hz h₂] at he
      exact ((h.small _ h₁).ne he).elim
    · rw [a.fresh _ hy h₁,a.old _ h₂] at he
      exact ((h.small _ h₂).ne he.symm).elim
    exact (h.back ho (hp y hy h₁) h₁).trans (hp z hz h₂)

/-- Each consumed root, including a skipped root, takes one tick in
addition to the ticks for the new tree. -/
theorem Forest.complete (hA : ∀ u v, v ∈ A u ↔ G u v) (h : Forest G P k s L) :
    ∃ t d, Forest G P (k + L.length) t [] ∧
      d + due A s = L.length + due A t ∧
      (step A)^[d] ⟨s,k,L,[]⟩ = ⟨t,k+L.length,[],[]⟩ := by
  induction L generalizing k s with
  | nil => exact ⟨s,0,h,rfl,rfl⟩
  | cons x L ih =>
    obtain ⟨t,d,a,ed⟩ := calls hA k (Fintype.card N) s x L [] h.good (Nat.le_add_left _ _)
    obtain ⟨u,e,b,eb,ee⟩ := ih (h.advance a)
    rw [List.length_cons,show k + (L.length+1) = k+1 + L.length by omega]
    refine ⟨u,e+(d+1),b,?_,?_⟩
    · have ha := a.ticks
      simp only [List.length_singleton] at ha
      omega
    · rw [iterate_add_apply,iterate_succ_apply,step,ed,ee]

variable {V : List N} {n m : ℕ}

structure Finished (G : N → N → Prop) (V : List N) (n : ℕ) (c : Config N) : Prop where
  idle : c.next = n ∧ c.roots = [] ∧ c.stack = []
  all : c.work.seen = univ
  forest : Forest G (Ordered (swap G) V) n c.work []

/-- A pass reaches the idle state by tick 2n + number of entries.
The machine can use any larger supplied bound as its clock. -/
theorem pass_spec (hn : n = Fintype.card N) (hv : ∀ x, x ∈ V) (hl : V.length = n)
    (hA : ∀ u v, v ∈ A u ↔ G u v) (hm : ∑ x, (A x).length ≤ m) :
    Finished G V n (pass V A n m) := by
  have base : Forest G (Ordered (swap G) V) 0 (blank N) V := by
    refine ⟨⟨by simp [blank],trivial⟩,id,fun x _ => hv x,?_,?_,?_,?_,?_⟩ <;>
      simp [blank,Work.seen]
  obtain ⟨t,d,h,hc,hd⟩ := base.complete hA
  rw [hl,zero_add] at h hd
  have ha : t.seen = univ := eq_univ_of_forall fun x => by
    by_contra hx
    exact List.not_mem_nil (h.rest x hx)
  have dur : d = 2*n + ∑ x, (A x).length := by
    simp [due,ha,sum_add_distrib,hl] at hc
    omega
  have hb : d ≤ 2*n + m := by omega
  have eq : pass V A n m = ⟨t,n,[],[]⟩ := by
    unfold pass start
    rw [clock_eq,← Nat.sub_add_cancel hb,iterate_add_apply,hd]
    exact iterate_fixed (by rw [step]) _
  rw [eq]
  exact ⟨⟨rfl,rfl,rfl⟩,ha,h⟩

end DFVS.RamScc
