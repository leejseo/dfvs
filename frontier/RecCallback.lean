import RecRoot
import TicketWindow

/-! # Restoration call convention for the full recursive program -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Segment)
open Slots (Words width)
open Induce (Mem Marks)
open Indexed (Mask oracleFree)
open TicketPatch (localWidth joint)

def upper (i : Fin 48) : Fin 345 := ⟨296+i.val,by omega⟩

def K (b : ℕ) := 2*b+1
def digits (q b : ℕ) := localWidth q (K b)
def bits (q b : ℕ) := digits q b+2

structure Image (q b : ℕ) (x : Data 48) (B D : Mem) (y : Data 345) : Prop where
  regs : ∀ i, y.regs (upper i) = x.regs i
  root : y.regs 344 = b
  mem : y.mem = joint q (K b) x.mem B D
  graph : Words (width q) B
  digit : Words (digits q b) D

/-- The worker receives the clamped root budget b and the local budget k.
Only the output bit of the controller changes. Scratch contents may change. -/
def Callback (worker : Segment 345) (q b c : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {d : Indexed.Data V}
    {j f k : ℕ} {x : Data 48} {N B D : Mem} {W : Mask V} {y : Data 345},
    k ≤ b → b ≤ q → Entry q j f k key d x → Marks x.mem key W (7*q) (8*q) →
    Budgets.Execution q x.mem N key d W k →
    Words (width q) N → Slots.Keep x.mem N (Slots.stride q) (42*(q*q)) →
    Slots.Reply N key (d.restore oracleFree W k).val (7*q) →
    Image q b x B D y → y.Bounded (bits q b) →
    ∃ (z : Data 345) (B' D' : Mem) (u : ℕ), worker.RunsTo (bits q b) y z u ∧
      u ≤ c*Budgets.charge d W k ∧
      Image q b (response x N (d.restore oracleFree W k).val) B' D' z

end DFVS.Flat.RecRAM
