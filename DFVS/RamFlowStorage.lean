import DFVS.RamFlow

/-!
# Storage during a search and a path replay

A pending frame can be represented by one pointer into an existing
row. No transition needs space proportional to a product of row lengths
and stack depth. The send invariant checks that a backwards dart has
positive current flow before the subtraction, including for proper
prefixes of a path.
-/
namespace DFVS.RamFlow
open Flow Finset Function
universe u
variable {N E : Type u} {g : Network N E} {f : E → ℕ}
  {b : Parent N E} {r : Rows N E} {d : Dart E} {L : List (Dart E)} {T : Pending E}
  {n m : ℕ}

def Oriented (g : Network N E) (r : Rows N E) : Prop :=
  ∀ v, ∀ e ∈ r v, origin g e = v

def ParentsAt (g : Network N E) (b : Parent N E) : Prop :=
  ∀ v d, b v = some (some d) → target g d = v

variable [Fintype N] [DecidableEq N]

def cells (r : Rows N E) := ∑ v, (r v).length

omit [Fintype N] in
theorem Oriented.prepend (h : Oriented g r) (d : Dart E) :
    Oriented g (RamFlow.prepend g r d) := by
  intro v e he
  by_cases hv : v = origin g d
  · subst v
    rw [RamFlow.prepend,update_self] at he
    rcases List.mem_cons.mp he with rfl|he
    · rfl
    exact h _ _ he
  rw [RamFlow.prepend,update_of_ne hv] at he
  exact h _ _ he

theorem cells_prepend (g : Network N E) (r : Rows N E) (d : Dart E) :
    cells (prepend g r d) = cells r + 1 := by
  unfold cells
  rw [← sum_erase_add _ _ (mem_univ (origin g d)),
    ← sum_erase_add _ (fun v => (r v).length) (mem_univ (origin g d))]
  have he : ∀ v ∈ univ.erase (origin g d), (prepend g r d v).length = (r v).length := by
    intro v hv
    rw [prepend,update_of_ne (mem_erase.mp hv).1]
  rw [sum_congr rfl he]
  simp [prepend,add_assoc]

omit [Fintype N] in
theorem ParentsAt.reset (h : ParentsAt g b) (v : N) :
    ParentsAt g (update b v none) := by
  intro x e he
  by_cases hx : x = v
  · subst x; simp at he
  rw [update_of_ne hx] at he
  exact h _ e he

omit [Fintype N] in
theorem ParentsAt.push (h : ParentsAt g b) (d : Dart E) :
    ParentsAt g (update b (target g d) (some (some d))) := by
  intro x e he
  by_cases hx : x = target g d
  · subst x
    simp only [update_self,Option.some.injEq] at he
    rw [he]
  rw [update_of_ne hx] at he
  exact h _ e he

/-- Unused space at vertices still to be discovered. -/
def space (b : Parent N E) (weight : N → ℕ) :=
  ∑ v, if (b v).isNone then weight v else 0

private theorem transfer (v : N) (a : Option (Dart E)) (hb : b v = none) (w : N → ℕ) :
    space (update b v (some a)) w + w v = space b w := by
  let cost (c : Parent N E) (u : N) := if (c u).isNone then w u else 0
  change (∑ u, cost (update b v (some a)) u) + _ = ∑ u, cost b u
  have he : ∀ u ∈ univ.erase v, cost (update b v (some a)) u = cost b u := by
    intro u hu
    simp only [cost,update_of_ne (mem_erase.mp hu).1]
  rw [← sum_erase_add _ _ (mem_univ v),← sum_erase_add _ (cost b) (mem_univ v),
      sum_congr rfl he]
  simp [cost,hb]

structure StackSafe (g : Network N E) (r : Rows N E) (f : E → ℕ)
    (b : Parent N E) (T : Pending E) (n m : ℕ) : Prop where
  trail : ∀ v, b v ≠ none → ∃ A, Trail g f b v A
  frame : ∀ l ∈ T, ∃ v, b v ≠ none ∧ l <:+ r v
  depth : T.length + space b (fun _ => 1) ≤ n
  darts : T.flatten.length + space b (fun v => (r v).length) ≤ 2*m

theorem StackSafe.init (g : Network N E) (f : E → ℕ) (hn : Fintype.card N = n)
    (hm : cells r ≤ 2*m) : StackSafe g r f (root g) [r g.src] n m := by
  have he (w : N → ℕ) : space (root g) w + w g.src = ∑ v, w v := by
    have := transfer (b := fun _ => none) g.src (none : Option (Dart E)) rfl w
    exact this
  constructor
  · intro v hv
    by_cases e : v = g.src
    · subst v; exact ⟨_,.root (by simp [root])⟩
    simp [root,e] at hv
  · intro l hl
    rw [List.mem_singleton.mp hl]
    exact ⟨g.src,by simp [root],⟨[],rfl⟩⟩
  · have h := he (fun _ => 1)
    simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one] at h
    rw [List.length_singleton,add_comm,h,hn]
  have h := he (fun v => (r v).length)
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
  rw [add_comm,h]
  exact hm

theorem StackSafe.pop (h : StackSafe g r f b ([] :: T) n m) :
    StackSafe g r f b T n m := by
  refine ⟨h.trail,fun l hl => h.frame _ (List.mem_cons_of_mem _ hl),?_,h.darts⟩
  have ht := h.depth
  rw [List.length_cons] at ht
  omega

theorem StackSafe.advance (h : StackSafe g r f b ((d::L)::T) n m) :
    StackSafe g r f b (L::T) n m := by
  refine ⟨h.trail,?_,h.depth,?_⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · obtain ⟨v,hv,he⟩ := h.frame _ List.mem_cons_self
      exact ⟨v,hv,(List.suffix_cons ..).trans he⟩
    exact h.frame _ (List.mem_cons_of_mem _ hl)
  have ht := h.darts
  simp only [List.flatten_cons,List.length_append,List.length_cons] at ht ⊢
  omega

theorem StackSafe.push (h : StackSafe g r f b ((d::L)::T) n m)
    (ho : Oriented g r) (hu : usable g f d = true) (hx : b (target g d) = none) :
    StackSafe g r f (update b (target g d) (some (some d))) (r (target g d)::L::T) n m := by
  have keep (v : N) (hv : b v ≠ none) :
      update b (target g d) (some (some d)) v = b v :=
    update_of_ne (by intro he; exact hv (he.symm ▸ hx)) _ _
  constructor
  · intro v hv
    by_cases e : v = target g d
    · subst v
      obtain ⟨x,hx',hs⟩ := h.frame _ List.mem_cons_self
      have es := ho x d (hs.subset List.mem_cons_self)
      obtain ⟨A,hA⟩ := h.trail _ (show b (origin g d) ≠ none by rwa [es])
      exact ⟨_,.next d (hA.keep keep) (fun hm => hA.marked _ hm hx) hu (update_self ..)⟩
    rw [update_of_ne e] at hv
    obtain ⟨A,hA⟩ := h.trail _ hv
    exact ⟨A,hA.keep keep⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact ⟨target g d,by simp,⟨[],rfl⟩⟩
    obtain ⟨v,hv,hs⟩ := h.advance.frame _ hl
    exact ⟨v,by rwa [keep _ hv],hs⟩
  · have ht := h.depth
    have he := transfer _ (some d) hx (fun _ => 1)
    simp only [List.length_cons] at ht ⊢
    omega
  have ht := h.darts
  have he := transfer _ (some d) hx (fun v => (r v).length)
  simp only [List.flatten_cons,List.length_append,List.length_cons] at ht ⊢
  omega

variable [DecidableEq E]

/-- The remaining dart stack is usable as the flow bank changes. -/
def Replay (g : Network N E) : (E → ℕ) → List (Dart E) → Prop
  | _, [] => True
  | f, d::L => usable g f d = true ∧ Replay g (write f d) L

/-- Every legal replay of the current prefix leaves a flow with which
the saved suffix can be sent. -/
def BackSafe (g : Network N E) (f : E → ℕ) (b : Parent N E) (v : N)
    (L : List (Dart E)) (n : ℕ) : Prop :=
  ∃ A, Trail g f b v A ∧ A.card + L.length ≤ n ∧
    ∀ q, g.Path f g.src v q A → Replay g q L

omit [Fintype N] in
private theorem next_replay {q : E → ℕ} {A : Finset N}
    (hp : g.Path f g.src (origin g d) q A) (hf : target g d ∉ A)
    (hu : usable g f d = true) :
    usable g q d = true ∧ g.Path f g.src (target g d) (write q d) (insert (target g d) A) := by
  have hq : usable g q d = true := by
    have he : q d.2 = f d.2 := hp.fresh hf (by
      cases hd : d.1 <;> simp [target,hd])
    simp only [usable,he]
    exact hu
  refine ⟨hq,.extend hp hf ?_⟩
  rcases d with ⟨_|_,e⟩
  · have hc : 0 < q e := of_decide_eq_true hq
    exact ⟨e,q e-1,rfl,Or.inr ⟨rfl,rfl,hc,by omega⟩⟩
  · exact ⟨e,q e+1,rfl,Or.inl ⟨rfl,rfl,of_decide_eq_true hq,rfl⟩⟩

omit [Fintype N] [DecidableEq N] in
theorem write_safe (h : ∀ e, f e ≤ g.cap e) (hu : usable g f d = true) :
    ∀ e, write f d e ≤ g.cap e := by
  intro a
  by_cases ha : a = d.2
  · subst a
    rw [write,update_self]
    have he := h d.2
    unfold usable at hu
    split at hu <;> rename_i hh <;> simp only [hh,Bool.false_eq_true,decide_eq_true_eq,↓reduceIte] at hu ⊢ <;> omega
  rw [write,update_of_ne ha]
  exact h a

omit [Fintype N] in
theorem BackSafe.next {v : N} (h : BackSafe g f b v L n) :
    match b v with
    | some (some e) => BackSafe g f b (origin g e) (e::L) n
    | _ => L.length ≤ n ∧ Replay g f L := by
  obtain ⟨A,hA,hs,hp⟩ := h
  cases hA with
  | root he =>
    rw [he]
    exact ⟨by omega,hp _ .start⟩
  | @next A e prev fresh he entry =>
    rw [entry]
    rw [card_insert_of_notMem fresh] at hs
    refine ⟨A,prev,by rw [List.length_cons]; omega,?_⟩
    intro q hq
    obtain ⟨hu,hh⟩ := next_replay hq fresh he
    exact ⟨hu,hp _ hh⟩

end DFVS.RamFlow
