import LinkRun
import WorkMemory

/-! # Placing a worker in the upper address bank -/
namespace DFVS.Flat.Link
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words)
open WorkMemory (pair)

variable {r R w W start ret n v : ℕ} {L : Layout r R}
  {P : Program .standard r} {Q : Program .standard R}
  {s t : State r} {M : Mem} {y z : Data R}

theorem Frame.pair (fr : Frame L w (2^w) y z) (hx : s.data.Bounded w)
    (go : Runs w P s t n) (init : y.mem = WorkMemory.pair w M s.data.mem)
    (view : View L w (2^w) t.data z) :
    z.mem = WorkMemory.pair w M t.data.mem := by
  have low (i : ℕ) (hi : Fits w i) : z.mem i = M i := by
    rw [fr.mem i (.inl hi),init,WorkMemory.low hi]
  have hi : WorkMemory.upper w z.mem = t.data.mem := by
    funext a
    exact fr.full hx go (fun k => by rw [init,WorkMemory.high]) view a
  exact (WorkMemory.split low).trans (congrArg (WorkMemory.pair w M) hi)

/-- An entry data configuration, with worker registers first and the
two reserved registers immediately following them. This describes the
calling convention and is not an instruction to copy the worker array. -/
def upper (h : r+2 ≤ R) (w : ℕ) (x : Data r) (y : Data R) : Data R :=
  initial h (2^w) x ⟨y.regs,pair w y.mem x.mem⟩

theorem upper_view (h : r+2 ≤ R) (w : ℕ) (x : Data r) (y : Data R) :
    View (Layout.low h) w (2^w) x (upper h w x y) :=
  initial_view h (fun a _ => WorkMemory.high _ _ _ a)

theorem upper_bounded (h : r+2 ≤ R) (hw : w+1 ≤ W) {x : Data r}
    (hx : x.Bounded w) (hy : y.Bounded W) : (upper h w x y).Bounded W := by
  apply initial_bounded h (high_room hw) hx
  refine ⟨hy.1,?_⟩
  intro a
  change Fits W (pair w y.mem x.mem a)
  unfold WorkMemory.pair
  split
  · exact hy.2 _
  exact (hx.2 _).mono (by omega)

/-- The complete postcondition in the caller. In particular, this
identifies the physical memory as a total function, allowing direct
composition with the next array program. -/
structure Returned (L : Layout r R) (w W : ℕ) (M : Mem) (x : Data r) (y z : Data R)
    (v : ℕ) : Prop where
  answer : z.regs L.temp = v
  view : View L w (2^w) x z
  frame : Frame L w (2^w) y z
  mem : z.mem = pair w M x.mem
  bounded : z.Bounded W

theorem Linked.upper (link : Linked L start ret P Q)
    (hw : w+1 ≤ W) (hp : ¬P.ReadsWidth)
    (hx : s.data.Bounded w) (hy : y.Bounded W)
    (reg : ∀ i, y.regs (L.reg i) = s.data.regs i) (base : y.regs L.base = 2^w)
    (mem : y.mem = pair w M s.data.mem)
    (go : Runs w P s t n) (stop : step w P t = .halt v) :
    ∃ z, Runs W Q ⟨loc start s.pc,y⟩ ⟨ret,z⟩ (2*(n+1)) ∧
      Returned L w W M t.data y z v := by
  have entry : View L w (2^w) s.data y :=
    ⟨reg,base,fun a _ => by rw [mem,WorkMemory.high]⟩
  obtain ⟨z,steps,result,view,fr⟩ := link.terminal (high_room hw) hp hx entry go stop
  exact ⟨z,steps,result,view,fr,fr.pair hx go mem view,steps.bounded hy⟩

theorem Linked.call (h : r+2 ≤ R) (link : Linked (Layout.low h) start ret P Q)
    (hw : w+1 ≤ W) (hp : ¬P.ReadsWidth)
    (hx : s.data.Bounded w) (hy : y.Bounded W)
    (go : Executes w P s v n) :
    ∃ t z, Runs w P s t (n-1) ∧ step w P t = .halt v ∧
      Runs W Q ⟨loc start s.pc,Link.upper h w s.data y⟩ ⟨ret,z⟩ (2*n) ∧
      Returned (Layout.low h) w W y.mem t.data (Link.upper h w s.data y) z v := by
  obtain ⟨t,m,r,stop,rfl⟩ := go
  have view := upper_view h w s.data y
  obtain ⟨z,steps,done⟩ := link.upper (M := y.mem) hw hp hx
    (upper_bounded h hw hx hy) view.regs view.base rfl r stop
  exact ⟨t,z,r,stop,steps,done⟩

end DFVS.Flat.Link
