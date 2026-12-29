import FlowData

/-!
# The search invariant after the wire scan

A pointer is decoded in the memory at entry. The frame condition
keeps the node stream, the row heads and the entire cell pool unchanged.
-/
namespace DFVS.Flat.FlowLive
open Cslib.WordRAM (Fits Block)
open Induce (Mem)
open Slots (Keep Words)
open RamFlow
open FlowData (Cell Row)

structure Layout (V E : Type) where
  g : Flow.Network V E
  key : V → ℕ
  addr : E → ℕ
  vs : List V
  L : List E
  old : Mem
  i : ℕ
  fb : ℕ
  par : ℕ
  head : ℕ
  q : ℕ
  stack : ℕ
  w : ℕ

variable {V E : Type} (x : Layout V E)

def Layout.stop := x.i+2*x.vs.length
def Layout.pool := x.head+x.q
def Layout.top := x.stack+x.vs.length
def Layout.ptr := Cell x.old x.key x.addr x.g x.pool x.stack
def Layout.row := Row x.old x.key x.addr x.g x.pool x.stack
def Layout.arr (v : V) := x.par+x.key v

structure Space : Prop where
  names : Keys.Names x.key x.q
  injective : Function.Injective x.addr
  range : ∀ e, x.fb ≤ x.addr e ∧ x.addr e < x.fb+x.L.length
  nodes : Block.HoldsList x.i (Induce.words x.key (Induce.diag x.vs)) x.old
  first : x.stop ≤ x.fb
  values : x.fb+x.L.length ≤ x.par
  parents : x.par+x.q ≤ x.head
  pos : 2 ≤ x.head
  cells : x.pool ≤ x.stack
  five : 5 ≤ x.top
  fit : Fits x.w x.top

def Frame (M N : Mem) : Prop :=
  ∀ z, z < x.fb ∨ (x.fb+x.L.length ≤ z ∧ z < x.par) ∨
    (x.par+x.q ≤ z ∧ z < x.stack) ∨ x.top ≤ z → N z = M z

def ParentWord : ℕ → Option (Option (Dart E)) → Prop
  | p, none => p = 0
  | p, some none => p = 1
  | p, some (some d) => x.ptr p d

def PendingAt (M : Mem) : Pending E → Prop
  | [] => True
  | L::T => x.row (M (x.stack+T.length)) L ∧ PendingAt M T

def PathAt (M : Mem) : List (Dart E) → Prop
  | [] => True
  | d::L => x.ptr (M (x.stack+L.length)) d ∧ PathAt M L

def Marked (M : Mem) (b : Parent V E) :=
  ∀ v, ParentWord x (M (x.arr v)) (b v)

def PhaseAt (M : Mem) (b : Parent V E) : PC V E → Prop
  | .clear L => Block.HoldsList (x.stop-2*L.length) (Induce.words x.key (Induce.diag L)) M ∧
    ∀ v, v ∉ L → ParentWord x (M (x.arr v)) (b v)
  | .scan T => Marked x M b ∧ PendingAt x M T
  | .back _ L | .send L => Marked x M b ∧ PathAt x M L
  | .halt _ => Marked x M b
  | _ => False

structure Live (M : Mem) (s : State V E) : Prop where
  frame : Frame x x.old M
  rows : ∀ v, x.row (x.old (x.head+x.key v)) (s.2.2.rows v)
  flow : ∀ e, M (x.addr e) = s.2.2.flow e
  phase : PhaseAt x M s.2.2.parent s.2.1

variable {x} {M N P : Mem} {p a : ℕ} {d : Dart E} {b : Parent V E}
  {T : Pending E} {L : List (Dart E)} {y : Option (Option (Dart E))}

theorem Frame.refl (x : Layout V E) (M : Mem) : Frame x M M := fun _ _ => rfl
theorem Frame.trans (h : Frame x M N) (j : Frame x N P) : Frame x M P :=
  fun z k => (j z k).trans (h z k)

theorem Space.head_at (s : Space x) (v : V) (h : Frame x x.old M) :
    M (x.head+x.key v) = x.old (x.head+x.key v) := by
  have := s.names.lt v
  have he := s.parents
  have hc := s.cells
  unfold Layout.pool at hc
  exact h _ (.inr (.inr (.inl (by omega))))

theorem Space.cell (s : Space x) (h : Frame x x.old M) (hc : x.ptr p d) :
    Cell M x.key x.addr x.g x.pool x.stack p d ∧ M (p+1) = x.old (p+1) := by
  obtain ⟨hl,hu,ht,ha,hk,hd,ho⟩ := hc
  have := s.parents
  unfold Layout.pool at hl
  have e (i : ℕ) (l : p ≤ i) (r : i < p+6) : M i = x.old i :=
    h _ (.inr (.inr (.inl (by omega))))
  exact ⟨⟨hl,hu,(e _ le_rfl (by omega)).trans ht,(e _ (by omega) (by omega)).trans ha,
    (e _ (by omega) (by omega)).trans hk,(e _ (by omega) (by omega)).trans hd,
    (e _ (by omega) (by omega)).trans ho⟩,e _ (by omega) (by omega)⟩

theorem Space.parent_zero (s : Space x) (h : ParentWord x p y) : p = 0 ↔ y = none := by
  have := s.pos
  rcases y with _|_|u
  · exact iff_of_true h rfl
  · change p = 1 at h
    simp [h]
  · have l : x.head+x.q ≤ p := h.1
    simp [show p ≠ 0 by omega]

theorem PendingAt.frame (h : PendingAt x M T)
    (fr : Keep M N x.stack (x.stack+T.length)) : PendingAt x N T := by
  induction T with
  | nil => trivial
  | cons a T ih =>
    rw [PendingAt] at h ⊢
    rw [List.length_cons] at fr
    rw [fr _ (by omega) (by omega)]
    exact ⟨h.1,ih h.2 (fr.sub le_rfl (by omega))⟩

theorem PathAt.frame (h : PathAt x M L)
    (fr : Keep M N x.stack (x.stack+L.length)) : PathAt x N L := by
  induction L with
  | nil => trivial
  | cons d L ih =>
    rw [PathAt] at h ⊢
    rw [List.length_cons] at fr
    rw [fr _ (by omega) (by omega)]
    exact ⟨h.1,ih h.2 (fr.sub le_rfl (by omega))⟩

end DFVS.Flat.FlowLive
