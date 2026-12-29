import RecAttach
import BackSolve
import WalkSweep

/-! # A single standard program with a bound on its first halt -/
namespace DFVS.Flat.EndAssembly
open Cslib.WordRAM
open Link (Fixed Segment)
open WalkISA.OuterLoop (Internal full full_good implements)
open RecRAM (upper K bits)
variable {n k q : ℕ} {B : Segment 296}

def code (B : Segment 296) : Program .standard 345 :=
  RecAttach.program Back.program Back.ticketPC (full B)

set_option maxRecDepth 20000 in
theorem restoration : Back.program.size = 871 ∧ Back.ticketPC = 710 := ⟨rfl,rfl⟩

theorem size (B : Segment 296) : (code B).length = 12231+(full B).size := by
  rw [code,RecAttach.size,restoration.1]

theorem fixed (hb : B.Good) : Fixed (code B) :=
  RecAttach.fixed Back.restore (full_good hb)

theorem time :
    (2123*(667112+128)+2)*(2^(k*logStar k+272*(k+1))*q) ≤
      2^(k*logStar k+303*(k+1))*q := by
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply le_trans (Nat.mul_le_mul_right _ (show 2123*(667112+128)+2 ≤ 2^31 by decide))
  rw [← pow_add]
  apply Nat.pow_le_pow_right Nat.two_pos
  omega
theorem solver (hb : Internal B) (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    let w := bits q (min k n)
    let t := 2^(k*logStar k+303*(k+1))*q
    ∃ z u, Runs w (code B) (State.init (Dedup.input es k)) ⟨8910,z⟩ u ∧
      run w (code B) t (State.init (Dedup.input es k)) = some (z.regs (upper 41),u+1) ∧
      z.Bounded w ∧
      Compression.Minimum (Indexed.relation n es) k
        ⟨(Slots.answer n es.length z.mem (z.regs (upper 41))).map Indexed.read,u+1⟩ ∧
      u+1 ≤ t := by
  obtain ⟨z,u,g,f,b,a,l⟩ :=
    RecAttach.solver es k Back.restore (implements hb (n+es.length+1) (K (min k n)))
  exact ⟨z,u,g,run_mono f time,b,a,l.trans time⟩

end DFVS.Flat.EndAssembly
