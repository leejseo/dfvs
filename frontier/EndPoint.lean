import EndAssembly
import EndSpec
import WalkISANode

/-! # Directed Feedback Vertex Set on the standard Word-RAM -/
namespace DFVS.Flat.EndPoint
open Cslib.WordRAM
open WalkISA.OuterLoop (full)
open RecRAM (bits K)
variable {n : ℕ}

def program : Program .standard 345 := EndAssembly.code WalkISA.NodeLoop.program

theorem internal : WalkISA.OuterLoop.Internal WalkISA.NodeLoop.program := by
  intro V d q K h b i a n p u M N T D y
  exact WalkISA.NodeLoop.execute

theorem fixed : Link.Fixed program := EndAssembly.fixed WalkISA.NodeLoop.good

theorem worker (q K : ℕ) :
    TicketBack.Implements (full WalkISA.NodeLoop.program) q K 667112 :=
  WalkISA.OuterLoop.implements internal q K

theorem width (q b : ℕ) :
    bits q b = max (2*q.log2+12) (8*b+13) := by
  unfold bits RecRAM.digits K TicketPatch.localWidth Slots.width
  omega

theorem solver (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    EndSpec.Raw program es k (bits q (min k n)) (2^(k*logStar k+303*(k+1))*q) :=
  EndAssembly.solver internal es k

/-- The input list, first halt, output cells, minimum property and time bound. -/
theorem dfvs (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    EndSpec.Exact program es k (max (2*q.log2+12) (8*min k n+13))
      (2^(k*logStar k+303*(k+1))*q) := by
  intro q
  rw [← width]
  exact EndSpec.exact_bits (RecAttach.callback Back.restore (worker _ _)) (solver es k)

end DFVS.Flat.EndPoint
