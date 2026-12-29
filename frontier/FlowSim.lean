import FlowLive
import FlowStep

/-! # Control and memory operations of the capped search -/
namespace DFVS.Flat.FlowLive
open Cslib.WordRAM (Fits)
open RamFlow FlowStep
open Induce (Mem)
open Function (update)

variable {V E : Type} {x : Layout V E} {M N : Mem} {k u j p : ℕ}
  {v : V} {e : E} {b : Parent V E} {y : Option (Option (Dart E))}

def pc : PC V E → ℕ
  | .scan _ => scanPC
  | .back .. => backPC
  | .send _ => sendPC
  | .halt ok => haltPC ok
  | _ => clearPC

def depth : PC V E → ℕ
  | .scan T => T.length
  | .back _ L | .send L => L.length
  | _ => 0

def cursor (x : Layout V E) : PC V E → ℕ
  | .clear L => x.stop-2*L.length
  | _ => x.stop

def vertex (x : Layout V E) : PC V E → ℕ
  | .back v _ => x.key v
  | _ => 0

def bank (x : Layout V E) (M : Mem) (s : State V E) : Bank :=
  ⟨M,x.key x.g.src,x.key x.g.dst,x.head,x.par,x.stack,x.i,x.stop,
    cursor x s.2.1,x.stack+depth s.2.1,s.1,vertex x s.2.1⟩

def Sim (x : Layout V E) (M : Mem) (s t : State V E) : Prop :=
  ∃ N, Tick x.w (pc s.2.1) (bank x M s) (pc t.2.1) (bank x N t) ∧ Live x N t

theorem Space.limits (a : Space x) :
    x.stop ≤ x.fb ∧ x.fb+x.L.length ≤ x.par ∧ x.par+x.q ≤ x.head ∧
    x.head+x.q ≤ x.stack ∧ x.stack+x.vs.length = x.top :=
  ⟨a.first,a.values,a.parents,a.cells,rfl⟩

theorem Space.fitHead (a : Space x) (v : V) : Fits x.w (x.head+x.key v) := by
  have := a.names.lt v
  have := a.limits
  exact a.fit.of_le (by omega)

theorem Space.fitParent (a : Space x) (v : V) : Fits x.w (x.par+x.key v) := by
  have := a.names.lt v
  have := a.limits
  exact a.fit.of_le (by omega)

theorem Space.location (a : Space x) (v : V) :
    x.par ≤ x.arr v ∧ x.arr v < x.par+x.q ∧ x.arr v < x.stack := by
  have := a.names.lt v
  have := a.limits
  unfold Layout.arr
  omega

theorem Space.parWrite (a : Space x) (M : Mem) (v : V) (p : ℕ) :
    Frame x M (update M (x.arr v) p) := by
  have := a.location v
  have := a.limits
  intro z hz
  exact Function.update_of_ne (by omega) _ _

theorem Space.flowWrite (a : Space x) (M : Mem) (e : E) (p : ℕ) :
    Frame x M (update M (x.addr e) p) := by
  have := a.range e
  have := a.limits
  intro z hz
  exact Function.update_of_ne (by omega) _ _

theorem Space.stackWrite (s : Space x) (M : Mem) (p : ℕ) (h : j < x.vs.length) :
    Frame x M (update M (x.stack+j) p) := by
  intro z hz
  have := s.limits
  exact Function.update_of_ne (by omega) _ _

theorem Space.marked (s : Space x) (h : Marked x M b)
    (fr : Slots.Keep M N x.par (x.par+x.q)) : Marked x N b := by
  intro v
  obtain ⟨l,r,_⟩ := s.location v
  rw [fr _ l r]
  exact h v

variable [DecidableEq V]

theorem Space.setMark (s : Space x) (h : Marked x M b) (hp : ParentWord x p y) (v : V) :
    Marked x (update M (x.arr v) p) (update b v y) := by
  intro u
  by_cases he : u = v
  · subst u; rw [Function.update_self,Function.update_self]; exact hp
  have ne : x.arr u ≠ x.arr v := fun eq => he (s.names.inj (Nat.add_left_cancel eq))
  rw [Function.update_of_ne ne,Function.update_of_ne he]
  exact h u

end DFVS.Flat.FlowLive
