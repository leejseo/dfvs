import DFVS.RamSccRows
import DFVS.RamProgram

/-!
# Residual SCCs in the subroutine machine

The four list scans and two search clocks are independent of classical
enumerations. Vertex and wire addresses and the two lengths are input.
The only per-wire operations are loading endpoints, flow and capacity,
two comparisons and up to four list insertions. Every search tick is
one of the fixed cases of RamScc.step.
-/
namespace DFVS.RamScc
open Flow Indexed
variable {N E : Type} [DecidableEq N]

def programFrom (g : Network N E) (f : E → ℕ) (V : List N) (L : List E) (n p : ℕ)
    (t : Tables N) (s : Work N) : Code (N → ℕ) := do
  let z ← Code.scan clear V t
  let a ← Code.scan (load g f) L z
  let w ← Code.scan reset V {s with out := []}
  let first ← Code.clock (step a.rev) (2*n+2*p) ⟨w,0,V,[]⟩
  let w' ← Code.scan reset V {first.work with out := []}
  let second ← Code.clock (step a.fwd) (2*n+2*p) ⟨w',0,first.work.out,[]⟩
  return second.work.tag

def program (g : Network N E) (f : E → ℕ) (V : List N) (L : List E) (n p : ℕ) :=
  programFrom g f V L n p (empty N) (blank N)

theorem time_programFrom (g : Network N E) (f : E → ℕ) (V : List N) (L : List E)
    (n p : ℕ) (t : Tables N) (s : Work N) :
    (programFrom g f V L n p t s).time = 3*V.length + L.length + 4*n + 4*p + 13 := by
  simp only [programFrom,Code.time_bind,Code.time_pure,Code.time_scan,Code.time_clock]
  omega

variable [Fintype N] [Fintype E] {V : List N} {L : List E} {n p : ℕ}

theorem programFrom_spec (g : Network N E) (f : E → ℕ)
    (hn : n = Fintype.card N) (hp : p = Fintype.card E)
    (hV : RamFlow.Enum V) (hL : RamFlow.Enum L) (t : Tables N) (s : Work N) :
    (programFrom g f V L n p t s).val = (residualNumbering g f V L n p hn hp hV hL).rank ∧
    (programFrom g f V L n p t s).time = 7*n + 5*p + 13 := by
  constructor
  · simp only [programFrom,Code.val_bind,Code.val_pure,Code.val_scan,Code.val_clock,clear_eq hV]
    let a := tables g f L
    change _ = rank V a.fwd a.rev n (2*p)
    rw [← rankFrom_eq (A := a.fwd) (B := a.rev) (n := n) (m := 2*p) hV.all s]
    simp only [rankFrom,initializeBanks,clock_eq]
    rfl
  · rw [time_programFrom,hV.length,hL.length]
    omega

theorem program_spec (g : Network N E) (f : E → ℕ)
    (hn : n = Fintype.card N) (hp : p = Fintype.card E)
    (hV : RamFlow.Enum V) (hL : RamFlow.Enum L) :
    (program g f V L n p).val = (residualNumbering g f V L n p hn hp hV hL).rank ∧
    (program g f V L n p).time = 7*n + 5*p + 13 :=
  programFrom_spec g f hn hp hV hL _ _

end DFVS.RamScc
