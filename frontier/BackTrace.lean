import BackRegisters
import LinkEnumeration

/-! # The ticket position within the reverse traversal -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (At Segment)
open Relocate (Reg Code left data)
open LinkTrial (Visits Service reply target)
open Slots (width Words)
open Induce (Mem)
open Indexed (Mask)

def hole : Segment 48 := ⟨1,fun _ => [.halt 0],fun _ => rfl⟩

theorem hole_good : hole.Good := by
  intro pc
  simp [hole,Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]

abbrev R := 48+16

variable {V : Type} [Fintype V] [DecidableEq V] {q a pc n : ℕ} {key : V → ℕ}
    {P : Code 48} {Q : Code R} {s t : State 48}

/-- The 16 high registers are unchanged at the ticket call. The only
changed register in the low block is the answer at 31. -/
inductive Trace (key : V → ℕ) (q : ℕ) (Q : Code R) (a K : ℕ) :
    State R → State R → ℕ → Prop where
  | code {s t : State R} {n : ℕ} (steps : Runs (width q+1) Q s t n) : Trace key q Q a K s t n
  | ticket {H : Indexed.Data V} {W : Mask V} {b : ℕ} {T B C : Mem} {v : Data 48}
      (pos : Q[a]? = some (.halt 0)) (req : Service q key H W b T B C v) (lim : (H.card W).val+b ≤ K) (f : Reg 16) (eq : f 3 = K) :
      Trace key q Q a K ⟨a,data (left 48 f) v⟩
        ⟨a+1,data (left 48 f) (reply q T C (H.disjoint W b).val v)⟩
        (TicketMachine.charge H W b)
  | seq {s u t : State R} {n m : ℕ} (x : Trace key q Q a K s u n) (y : Trace key q Q a K u t m) :
      Trace key q Q a K s t (n+m)

theorem lift {K : ℕ} (p : At Q pc (put 16 pc P)) (r : Visits key q P a hole K s t n) (f : Reg 16) (eq : f 3 = K) :
    Trace key q Q (pc+target a) K ⟨pc+s.pc,data (left 48 f) s.data⟩
      ⟨pc+t.pc,data (left 48 f) t.data⟩ n := by
  induction r with
  | code go => exact .code (run p go f)
  | call site req lim =>
    have e : P[target a]? = some (.halt 0) := site.single
    have h : Q[pc+target a]? = some (.halt 0) := by
      apply p
      rw [put,List.getElem?_map,e]; rfl
    simp only [show hole.size = 1 from rfl,← Nat.add_assoc]
    exact .ticket h req lim f eq
  | seq _ _ x y => exact x.seq y

def compression : Segment R := reserve 16 (LinkCarry.enumerate hole)

theorem good : compression.Good := reserve_good (LinkCarry.safe hole_good) _

theorem size : compression.size = 506 := by
  change (LinkCarry.enumerate hole).size = _
  rw [LinkCarry.size]; rfl

end DFVS.Flat.Back
