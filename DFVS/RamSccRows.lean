import DFVS.RamSccOrder
import DFVS.RamFlowBase

/-!
# Forward and backward adjacency tables of a residual network

Test both orientations of each wire once. A usable orientation adds
one cell to each table. Even for parallel wires and loops, neither
sorting nor checking for duplicates is necessary.
-/

namespace DFVS.RamScc
open Flow Function Finset
universe u
variable {N E : Type u}

structure Tables (N : Type u) where
  fwd : N → List N
  rev : N → List N

def empty (N : Type u) : Tables N := ⟨fun _ => [],fun _ => []⟩

variable [DecidableEq N]

def clear (t : Tables N) (x : N) : Tables N :=
  ⟨update t.fwd x [],update t.rev x []⟩

def emit (t : Tables N) (x y : N) : Tables N :=
  ⟨update t.fwd x (y :: t.fwd x),update t.rev y (x :: t.rev y)⟩

def load (g : Network N E) (f : E → ℕ) (t : Tables N) (e : E) : Tables N :=
  let x := g.tail e
  let y := g.head e
  let a := f e
  let t' := if a < g.cap e then emit t x y else t
  if 0 < a then emit t' y x else t'

def tables (g : Network N E) (f : E → ℕ) (L : List E) : Tables N :=
  L.foldl (load g f) (empty N)

private theorem cleared (V : List N) (t : Tables N) (x : N) :
    (V.foldl clear t).fwd x = (if x ∈ V then [] else t.fwd x) ∧
    (V.foldl clear t).rev x = (if x ∈ V then [] else t.rev x) := by
  induction V generalizing t with
  | nil => simp
  | cons v V ih =>
    rw [List.foldl_cons,(ih _).1,(ih _).2]
    by_cases hx : x = v
    · simp [hx,clear]
    simp [clear,hx]

theorem clear_eq {V : List N} (hv : RamFlow.Enum V) (t : Tables N) :
    V.foldl clear t = empty N := by
  have hf : (V.foldl clear t).fwd = fun _ => [] :=
    funext fun x => (cleared V t x).1.trans (if_pos (hv.all _))
  have hr : (V.foldl clear t).rev = fun _ => [] :=
    funext fun x => (cleared V t x).2.trans (if_pos (hv.all _))
  calc
    V.foldl clear t = ⟨(V.foldl clear t).fwd,(V.foldl clear t).rev⟩ := rfl
    _ = empty N := by rw [hf,hr]; rfl

variable [Fintype N]

structure Represents (t : Tables N) (G : N → N → Prop) (m : ℕ) : Prop where
  fwd : ∀ u v, v ∈ t.fwd u ↔ G u v
  rev : ∀ u v, v ∈ t.rev u ↔ G v u
  fwd_len : ∑ x, (t.fwd x).length ≤ m
  rev_len : ∑ x, (t.rev x).length ≤ m

private theorem prepend_length (A : N → List N) (x y : N) :
    (∑ v, (update A x (y :: A x) v).length) = (∑ v, (A v).length) + 1 := by
  have eq (v : N) : (update A x (y :: A x) v).length =
      (A v).length + if x = v then 1 else 0 := by
    by_cases h : v = x
    · simp [h]
    simp [h,Ne.symm h]
  simp_rw [eq]
  rw [sum_add_distrib,sum_ite_eq]
  simp

variable {t : Tables N} {G : N → N → Prop} {m : ℕ}

private theorem Represents.add (h : Represents t G m) (x y : N) :
    Represents (emit t x y) (fun u v => G u v ∨ (x = u ∧ y = v)) (m+1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v
    by_cases he : u = x
    · subst u
      simp only [emit,update_self,List.mem_cons,h.fwd]
      grind
    simp [emit,he,Ne.symm he,h.fwd]
  · intro u v
    by_cases he : u = y
    · subst u
      simp only [emit,update_self,List.mem_cons,h.rev]
      grind
    simp [emit,he,Ne.symm he,h.rev]
  · exact (prepend_length _ _ _).trans_le (Nat.add_le_add_right h.fwd_len _)
  · exact (prepend_length _ _ _).trans_le (Nat.add_le_add_right h.rev_len _)

omit [DecidableEq N] in
private theorem Represents.weaken (h : Represents t G m) : Represents t G (m+1) :=
  ⟨h.fwd,h.rev,Nat.le.step h.fwd_len,Nat.le.step h.rev_len⟩

private theorem Represents.conditional (h : Represents t G m) (x y : N)
    (p : Prop) [Decidable p] :
    Represents (if p then emit t x y else t)
      (fun u v => G u v ∨ (x = u ∧ y = v ∧ p)) (m+1) := by
  by_cases hp : p
  · rw [if_pos hp]; simpa only [hp,and_true] using h.add x y
  · rw [if_neg hp]; simpa only [hp,and_false,or_false] using h.weaken

def relation (g : Network N E) (f : E → ℕ) (L : List E) (x y : N) :=
  ∃ e ∈ L, (g.tail e = x ∧ g.head e = y ∧ f e < g.cap e) ∨
            (g.head e = x ∧ g.tail e = y ∧ 0 < f e)

theorem tables_spec (g : Network N E) (f : E → ℕ) (L : List E) :
    Represents (tables g f L) (relation g f L) (2*L.length) := by
  induction L using List.reverseRecOn with
  | nil => constructor <;> simp [tables,empty,relation]
  | append_singleton L e ih =>
    have hr := (ih.conditional (g.tail e) (g.head e) (f e < g.cap e)).conditional
      (g.head e) (g.tail e) (0 < f e)
    have he : relation g f (L ++ [e]) = fun x y =>
        (relation g f L x y ∨ (g.tail e = x ∧ g.head e = y ∧ f e < g.cap e)) ∨
        (g.head e = x ∧ g.tail e = y ∧ 0 < f e) := by
      funext x y
      apply propext
      simp only [relation,List.mem_append,List.mem_singleton]
      grind
    rw [he,List.length_append,List.length_singleton,show 2*(L.length+1) = 2*L.length+1+1 by omega]
    unfold tables
    rw [List.foldl_append]
    exact hr

variable [Fintype E] {n p : ℕ} {V : List N} {L : List E}

theorem residualRows (g : Network N E) (f : E → ℕ) (hp : p = Fintype.card E)
    (hV : RamFlow.Enum V) (hL : RamFlow.Enum L) :
    Rows V (tables g f L).fwd (tables g f L).rev (g.Arc f) (2*p) := by
  have h := tables_spec g f L
  have he : relation g f L = g.Arc f := by
    funext x y
    simp only [relation,hL.all,true_and,Network.Arc]
  rw [he,hL.length,← hp] at h
  exact ⟨hV.all,hV.nodup,h.fwd,h.rev,h.fwd_len,h.rev_len⟩

/-- The same interface as Network.numbering, now with supplied address
lists, size headers and an explicit execution schedule. -/
def residualNumbering (g : Network N E) (f : E → ℕ) (V : List N) (L : List E) (n p : ℕ)
    (hn : n = Fintype.card N) (hp : p = Fintype.card E)
    (hV : RamFlow.Enum V) (hL : RamFlow.Enum L) : g.Numbering f :=
  let t := tables g f L
  numbering g f V t.fwd t.rev n (2*p) hn (residualRows g f hp hV hL)

end DFVS.RamScc
