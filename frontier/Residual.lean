import ResidualEdges
import ResidualRows
import ResidualPass
import Copy

/-! # Residual labels from the wire and flow arrays -/
namespace DFVS.Flat.Residual
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words WritesIn)
open SccStore (vector Table)
open ResidualEdges (edges)

variable {V E : Type} {vs : List V} {L : List E} {key : V → ℕ}
  {g : Flow.Network V E} {f : E → ℕ} {M N : Mem} {w i c fb j b q : ℕ}

def cost (vs : List V) (L : List E) :=
  12*vs.length+2 + ResidualEdges.cost L + (9*vs.length+40*L.length+3) +
    ResidualPass.cost vs L

theorem cost_eq (vs : List V) (L : List E) :
    cost vs L = 121*vs.length+149*L.length+15 := by
  unfold cost ResidualEdges.cost
  rw [ResidualPass.cost_eq]
  omega

variable [DecidableEq V]

structure Computed (w q i c fb j b : ℕ) (M N : Mem) (key : V → ℕ)
    (g : Flow.Network V E) (f : E → ℕ) (vs : List V) (L : List E) : Prop where
  words : Words w N
  frame : WritesIn M N j (b+13*q)
  ranks : ∀ v, N (b+6*q+key v) = (RamScc.program g f vs L vs.length L.length).val v + 1
  size : ResidualRows.cost vs (edges g f L) ≤ 9*vs.length+40*L.length+3
  trace : ∃ A B C,
    Copy.Copied w M A i j (vector key vs) ∧
    ResidualEdges.Built w c fb (j+2*vs.length) A B key g f L ∧
    ResidualRows.Built w q b j B C key vs (edges g f L) ∧
    ResidualPass.Done w q b j C N key g f vs L

variable [Fintype V] [Fintype E]

theorem execute (hv : RamFlow.Enum vs) (he : RamFlow.Enum L) (hn : Keys.Names key q)
    (hq : vs.length+2*L.length+1 ≤ q) (hm : Words w M)
    (hi : i+2*vs.length ≤ j) (hc : c+3*L.length ≤ j) (hf : fb+L.length ≤ j)
    (hb : j+2*q ≤ b) (hw : Fits w (b+13*q))
    (nodes : Block.HoldsList i (vector key vs) M)
    (wires : Block.HoldsList c (L.flatMap (NetLayout.record key g)) M)
    (flow : Block.HoldsList fb (L.map f) M) :
    ∃ N, Computed w q i c fb j b M N key g f vs L := by
  have hl := SccStore.length_vector key vs
  obtain ⟨A,a⟩ := Copy.copy (j := j) nodes (.inl (by omega)) (hw.of_le (by omega)) (hw.of_le (by omega))
  have wa : Words w A := a.fits hm (hw.of_le (by omega))
  have rwires := wires.frame (mem' := A) (fun z _ h => a.written.away z
    (.inl (by rw [NetLayout.length] at h; omega)))
  have rflow := flow.frame (mem' := A) (fun z _ h => a.written.away z
    (.inl (by rw [List.length_map] at h; omega)))
  obtain ⟨B,y⟩ := ResidualEdges.execute wa rwires rflow (b := j+2*vs.length)
    (by omega) (by omega) (hw.of_le (by omega))
  have vol := ResidualEdges.length_le g f L
  obtain ⟨C,z⟩ := ResidualRows.execute hv hn (es := edges g f L) (by omega) y.words (b := b)
    (i := j) (by omega) (hw.of_le (by omega)) (by omega) (y.append a.written.held (congrArg (j+·) hl))
  have diag : Block.HoldsList j (vector key vs) C := by
    apply a.written.held.frame
    intro u _ h
    exact (z.frame _ (.inl (by omega))).trans (y.frame _ (.inl (by omega)))
  have eq : ResidualRows.tables (edges g f L) = RamScc.tables g f L := ResidualEdges.tables g f L
  have tf : Table key (RamScc.tables g f L).fwd b q b C := by rw [← eq]; exact z.forward
  have tr : Table key (RamScc.tables g f L).rev b q (b+q) C := by rw [← eq]; exact z.reverse
  obtain ⟨N,n⟩ := ResidualPass.execute (b := b) (i := j) hv he hn hq z.words (by omega) (by omega) hw diag tf tr
  refine ⟨N,n.words,?_,n.ranks,?_,A,B,C,a,y,z,n⟩
  · intro u h
    exact (n.frame u (by omega)).trans ((z.frame u (by omega)).trans
      ((y.frame u (by omega)).trans (a.written.away u (by omega))))
  · unfold ResidualRows.cost
    omega

end DFVS.Flat.Residual
