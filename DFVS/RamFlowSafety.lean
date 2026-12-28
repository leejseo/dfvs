import DFVS.RamFlowStorage

/-!
# An invariant at every intermediate transition of capped flow

Unlike the final correctness theorem, the space bound starts with empty
banks, as in the programs used by the indexed split-network queries.
The input assignment may be any capacity-bounded one. In particular a
reverse search may start with the assignment returned by the forward run.
-/
namespace DFVS.RamFlow
open Flow Finset Function
universe u
variable {N E : Type u} [Fintype N] [DecidableEq N] [DecidableEq E]

def Phase (g : Network N E) (n m : ℕ) (w : Banks N E) : PC N E → Prop
  | .wipe L => L.length ≤ n ∧ w.rows = fun _ => []
  | .load L => cells w.rows + 2*L.length ≤ 2*m
  | .clear L => L.length ≤ n ∧ ∀ v, v ∉ L → w.parent v = none
  | .scan T => StackSafe g w.rows w.flow w.parent T n m
  | .back v L => BackSafe g w.flow w.parent v L n
  | .send L => L.length ≤ n ∧ Replay g w.flow L
  | .halt _ => True

structure Safe (g : Network N E) (n m p : ℕ) (s : State N E) : Prop where
  counter : s.1 ≤ p
  flow : ∀ e, s.2.2.flow e ≤ g.cap e
  parents : ParentsAt g s.2.2.parent
  table : Oriented g s.2.2.rows
  storage : cells s.2.2.rows ≤ 2*m
  phase : Phase g n m s.2.2 s.2.1

variable {g : Network N E} {p a n m : ℕ} {s : State N E} {vs : List N}
  {r : Rows N E} {f : E → ℕ} {b : Parent N E}

theorem safe_initial (g : Network N E) (vs : List N) (m p : ℕ) :
    Safe g vs.length m p (initial vs p blank) := by
  refine ⟨le_rfl,fun _ => Nat.zero_le _,?_,?_,?_,le_rfl,rfl⟩
  · intro v d h; contradiction
  · intro v e h; contradiction
  simp [initial,blank,cells]

private theorem clear_entry (g : Network N E) (hv : Enum vs) (m : ℕ) (w : Banks N E) :
    Phase g vs.length m w (.clear vs) :=
  ⟨le_rfl,fun v h => (h (hv.all v)).elim⟩

private theorem depart (hv : Enum vs) (es : List E) (start : E → ℕ)
    (h : Safe g vs.length es.length p (a,.scan [],⟨r,f,b⟩)) :
    Safe g vs.length es.length p (step g vs es start (a,.scan [],⟨r,f,b⟩)) := by
  simp only [step]
  split
  · exact ⟨h.counter,h.flow,h.parents,h.table,h.storage,trivial⟩
  rename_i hn
  split
  · exact ⟨h.counter,h.flow,h.parents,h.table,h.storage,trivial⟩
  have hs : StackSafe g r f b [] vs.length es.length := h.phase
  have hd : b g.dst ≠ none := fun he => hn (by simp [he])
  obtain ⟨A,ha⟩ := hs.trail _ hd
  refine ⟨(Nat.sub_le _ _).trans h.counter,h.flow,h.parents,h.table,h.storage,?_⟩
  exact ⟨A,ha,(card_le_univ A).trans_eq hv.length.symm,fun _ _ => trivial⟩

theorem Safe.step (hv : Enum vs) (es : List E) (start : E → ℕ)
    (hstart : ∀ e, start e ≤ g.cap e) (h : Safe g vs.length es.length p s) :
    Safe g vs.length es.length p (RamFlow.step g vs es start s) := by
  rcases s with ⟨a,pc,r,f,b⟩
  cases pc with
  | wipe L =>
    obtain ⟨hl,hr⟩ : L.length ≤ vs.length ∧ r = fun _ => [] := h.phase
    subst r
    cases L with
    | nil =>
      exact ⟨h.counter,h.flow,h.parents,h.table,h.storage,by simp [RamFlow.step,Phase,cells]⟩
    | cons v L =>
      have he : update (fun _ => ([] : List (Dart E))) v [] = fun _ => [] := by
        funext u
        by_cases hu : u = v <;> simp [hu]
      simp only [RamFlow.step,he]
      rw [List.length_cons] at hl
      exact ⟨h.counter,h.flow,h.parents,h.table,h.storage,by exact ⟨by omega,rfl⟩⟩
  | load L =>
    cases L with
    | nil => exact ⟨h.counter,h.flow,h.parents,h.table,h.storage,clear_entry g hv _ _⟩
    | cons e L =>
      have hd : cells r + 2*(e::L).length ≤ 2*es.length := h.phase
      have hs : cells (loadWire g r e) + 2*L.length ≤ 2*es.length := by
        rw [loadWire,cells_prepend,cells_prepend]
        rw [List.length_cons] at hd
        omega
      change Safe g vs.length es.length p
        (a,.load L,⟨loadWire g r e,update f e (start e),b⟩)
      refine ⟨h.counter,?_,h.parents,(h.table.prepend (true,e)).prepend (false,e),?_,hs⟩
      · intro i
        change update f e (start e) i ≤ _
        by_cases hi : i = e
        · rw [hi,update_self]; exact hstart _
        rw [update_of_ne hi]; exact h.flow _
      exact (Nat.le_add_right ..).trans hs
  | clear L =>
    obtain ⟨hl,hb⟩ : L.length ≤ vs.length ∧ ∀ v, v ∉ L → b v = none := h.phase
    cases L with
    | nil =>
      have he : b = fun _ => none := funext fun v => hb v (by simp)
      subst b
      refine ⟨h.counter,h.flow,?_,h.table,h.storage,StackSafe.init g f hv.length.symm h.storage⟩
      intro v d hd
      by_cases hm : v = g.src <;> simp [RamFlow.step,hm] at hd
    | cons v L =>
      rw [List.length_cons] at hl
      refine ⟨h.counter,h.flow,h.parents.reset v,h.table,h.storage,?_⟩
      change L.length ≤ vs.length ∧ ∀ x, x ∉ L → update b v none x = none
      refine ⟨by omega,?_⟩
      intro x hx
      by_cases he : x = v
      · rw [he,update_self]
      rw [update_of_ne he]; exact hb x (by simp [he,hx])
  | scan T =>
    have hs : StackSafe g r f b T vs.length es.length := h.phase
    rcases T with _|⟨_|⟨d,L⟩,T⟩
    · exact depart hv es start h
    · exact ⟨h.counter,h.flow,h.parents,h.table,h.storage,hs.pop⟩
    simp only [RamFlow.step,Bool.and_eq_true,Option.isNone_iff_eq_none]
    split
    · rename_i he
      exact ⟨h.counter,h.flow,h.parents.push d,h.table,h.storage,hs.push h.table he.1 he.2⟩
    exact ⟨h.counter,h.flow,h.parents,h.table,h.storage,hs.advance⟩
  | back v L =>
    have hs : BackSafe g f b v L vs.length := h.phase
    have ht := hs.next
    simp only [RamFlow.step]
    cases he : b v with
    | none => rw [he] at ht; exact ⟨h.counter,h.flow,h.parents,h.table,h.storage,ht⟩
    | some x =>
      cases x <;> rw [he] at ht <;> exact ⟨h.counter,h.flow,h.parents,h.table,h.storage,ht⟩
  | send L =>
    obtain ⟨hl,hu⟩ : L.length ≤ vs.length ∧ Replay g f L := h.phase
    cases L with
    | nil => exact ⟨h.counter,h.flow,h.parents,h.table,h.storage,clear_entry g hv _ _⟩
    | cons d L =>
      rw [Replay] at hu
      rw [List.length_cons] at hl
      exact ⟨h.counter,write_safe h.flow hu.1,h.parents,h.table,h.storage,by
        exact ⟨(Nat.le_succ _).trans hl,hu.2⟩⟩
  | halt => exact h

/-- All states, including partially loaded tables and partially sent
paths, satisfy the same bounds. The time parameter can exceed the
deadline since the machine remains at its halt instruction. -/
theorem safe_iterate (hv : Enum vs) (es : List E) (start : E → ℕ)
    (hs : ∀ e, start e ≤ g.cap e) (p t : ℕ) :
    Safe g vs.length es.length p ((step g vs es start)^[t] (initial vs p blank)) := by
  induction t with
  | zero => exact safe_initial ..
  | succ t ih =>
    rw [iterate_succ_apply']
    exact ih.step hv es start hs

end DFVS.RamFlow
