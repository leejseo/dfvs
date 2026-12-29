import SccBase

/-! # Live cells in one DFS pass

Rows never change. A stack frame holds a key and a pointer to the
unconsumed suffix of its row. The first word of the label bank for
each vertex is zero until the vertex is discovered. Thereafter it
holds the tree number plus one.
-/
namespace DFVS.Flat.SccStore
open Cslib.WordRAM RamScc SccBase
open Induce (Mem)
open Slots (Keep WritesIn Words)

variable {V : Type} {key : V → ℕ} {A : V → List V} {M N : Mem}
  {b q i j r o n w p : ℕ} {L : List V} {S : List (V × List V)}

def tags (b q : ℕ) := b+6*q
def bottom (b q : ℕ) := b+7*q
def top (b q n : ℕ) := bottom b q+2*n
def vector (key : V → ℕ) (L : List V) := Induce.words key (Induce.diag L)
@[simp] theorem length_vector (key : V → ℕ) (L : List V) :
    (vector key L).length = 2*L.length := by simp [vector,Induce.diag]

theorem cons_vec (key : V → ℕ) (x : V) (L : List V) :
    vector key (x :: L) = key x :: key x :: vector key L := rfl

/-- A root list below the tags is read from the input. For the
second pass it is the preceding output, just above the stack. -/
structure Space (w q b h r o : ℕ) : Prop where
  pos : 0 < b
  hlo : b ≤ h
  hhi : h+q ≤ tags b q
  room : Fits w o
  roots : r ≤ tags b q ∨ b+11*q ≤ r
  sep : r+2*q ≤ o
  endSpace : b+11*q ≤ o

def Table (key : V → ℕ) (A : V → List V) (b q h : ℕ) (M : Mem) :=
  ∀ x, Row M key b (tags b q) (M (h+key x)) (A x)

def Frames (key : V → ℕ) (b q : ℕ) (M : Mem) : List (V × List V) → Prop
  | [] => True
  | (x,L) :: S =>
    M (top b q S.length) = key x ∧
    Row M key b (tags b q) (M (top b q S.length+1)) L ∧ Frames key b q M S

theorem row_frame (h : Row M key b i p L) (a : Keep M N b i) :
    Row N key b i p L := by
  induction L generalizing p with
  | nil => exact h
  | cons x L ih =>
    rw [Row] at h ⊢
    obtain ⟨lo,hi,hx,hr⟩ := h
    rw [a p lo (by omega),a (p+1) (by omega) (by omega)]
    exact ⟨lo,hi,hx,ih hr⟩

theorem frames_frame (h : Frames key b q M S) (a : Keep M N b (tags b q))
    (f : Keep M N (bottom b q) (top b q S.length)) : Frames key b q N S := by
  induction S with
  | nil => trivial
  | cons u S ih =>
    rcases u with ⟨x,L⟩
    rw [Frames] at h ⊢
    have hh : top b q ((x,L)::S).length = top b q S.length + 2 := by
      simp [top]; omega
    have hl : bottom b q ≤ top b q S.length := Nat.le_add_right _ _
    rw [hh] at f
    rw [f _ hl (by omega),f (top b q S.length+1) (by omega) (by omega)]
    exact ⟨h.1,row_frame h.2.1 a,ih h.2.2 (f.sub le_rfl (by omega))⟩

variable {h : ℕ} {c : Config V}

def Tagged (key : V → ℕ) (b q : ℕ) (M : Mem) (u : Work V) :=
  ∀ v, M (tags b q + key v) = if u.mark v then u.tag v + 1 else 0

structure Live (key : V → ℕ) (A : V → List V) (b q h r o : ℕ)
    (c : Config V) (M : Mem) : Prop where
  table : Table key A b q h M
  roots : Block.HoldsList (r-2*c.roots.length) (vector key c.roots) M
  output : Block.HoldsList (o-2*c.work.out.length) (vector key c.work.out) M
  marks : Tagged key b q M c.work
  stack : Frames key b q M c.stack
  number : c.stack ≠ [] → 0 < c.next

theorem Space.table (hs : Space w q b h r o) (hn : Keys.Names key q)
    (t : Table key A b q h M) (hk : Keep M N b (tags b q)) :
    Table key A b q h N := by
  intro v
  have := hs.hlo
  have := hs.hhi
  have := hn.lt v
  rw [hk _ (by omega) (by omega)]
  exact row_frame (t v) hk

theorem Space.input (hs : Space w q b h r o) (hl : L.length ≤ q)
    (a : Block.HoldsList (r-2*L.length) (vector key L) M)
    (f : WritesIn M N (tags b q) (b+9*q)) :
    Block.HoldsList (r-2*L.length) (vector key L) N := by
  apply a.frame
  intro z l t
  rw [length_vector] at t
  have := hs.roots
  apply f
  unfold tags at *
  omega

theorem Space.result (hs : Space w q b h r o) (hl : L.length ≤ q)
    (a : Block.HoldsList (o-2*L.length) (vector key L) M)
    (f : WritesIn M N (tags b q) (b+9*q)) :
    Block.HoldsList (o-2*L.length) (vector key L) N :=
  a.frame fun _ l _ => f _ (.inr (by have := hs.endSpace; omega))

theorem pair_frame (M : Mem) (i x y : ℕ) :
    WritesIn M (Function.update (Function.update M i x) (i+1) y) i (i+2) := by
  intro z h
  rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

theorem update_frame (M : Mem) (i x : ℕ) :
    WritesIn M (Function.update M i x) i (i+1) :=
  fun _ hz => Function.update_of_ne (by omega) _ _

theorem Word_update (h : Words w M) (hx : Fits w j) (i : ℕ) :
    Words w (Function.update M i j) := by
  intro z
  by_cases hz : z = i
  · subst z; simpa
  rw [Function.update_of_ne hz]
  exact h _

def pushed (key : V → ℕ) (b q h sp num : ℕ) (M : Mem) (x : V) : Mem :=
  Function.update (Function.update (Function.update M (tags b q+key x) num) sp (key x))
    (sp+1) (M (h+key x))

theorem push_frame (hn : Keys.Names key q) (l : bottom b q ≤ i) (u : i+2 ≤ b+9*q)
    (h k : ℕ) (M : Mem) (x : V) :
    WritesIn M (pushed key b q h i k M x) (tags b q) (b+9*q) := by
  have := hn.lt x
  unfold bottom at l
  refine ((update_frame M (tags b q+key x) k).widen ?_ ?_).trans ?_
  · unfold tags; omega
  · unfold tags; omega
  · exact (pair_frame _ _ _ _).widen (by unfold tags; omega) u

end DFVS.Flat.SccStore
