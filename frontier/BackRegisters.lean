import Relocate
import LinkChoice

/-! # Extra registers for suspended loops -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg At Fixed Segment)
open Relocate (Reg Code left data instr)

variable {n m pc w : ℕ} {P : Code n} {Q : Code (n+m)}

def put (m : ℕ) (pc : ℕ) (P : Code n) :=
  P.map (instr (Fin.castAdd m) pc (fun i => .halt (Fin.castAdd m i)))

def reserve (m : ℕ) (A : Segment n) : Segment (n+m) where
  size := A.size
  code pc := put m pc (A.code 0)
  length pc := by rw [put,List.length_map,A.length]

theorem put_fixed (h : Fixed P) (m pc : ℕ) : Fixed (put m pc P) := by
  constructor
  · intro f hf
    obtain ⟨u,e,rfl⟩ := List.mem_map.mp hf
    have a := h.1 u e
    cases u <;> exact a
  rintro ⟨f,hf,v⟩
  obtain ⟨u,e,rfl⟩ := List.mem_map.mp hf
  apply h.2
  refine ⟨u,e,?_⟩
  cases u with
  | op o => cases o <;> exact v
  | _ => exact v

theorem reserve_good {A : Segment n} (h : A.Good) (m : ℕ) :
    (reserve m A).Good := fun b => put_fixed (h 0) m b

def low (x : Data (n+m)) : Data n := ⟨fun i => x.regs (Fin.castAdd m i),x.mem⟩
def high (x : Data (n+m)) : Reg m := fun i => x.regs (Fin.natAdd n i)

theorem together (x : Data (n+m)) : data (left n (high x)) (low x) = x := by
  refine Data.ext ?_ rfl
  funext i
  induction i using Fin.addCases with
  | left j => exact Fin.append_left _ _ _
  | right j => exact Fin.append_right _ _ _

theorem endReg (x : Data n) (f : Reg m) (r : Fin (n+m)) (h : n ≤ r.val) :
    (data (left n f) x).regs r = f ⟨r.val-n,by omega⟩ := by
  induction r using Fin.addCases with
  | left i =>
    change n ≤ i.val at h
    omega
  | right i =>
    rw [show (data (left n f) x).regs (Fin.natAdd n i) = f i from Fin.append_right _ _ _]
    congr 1; exact Fin.ext (show i.val = n+i.val-n by omega)

theorem run {s t : State n} {k : ℕ} (place : At Q pc (put m pc P))
    (go : Runs w P s t k) (f : Reg m) :
    Runs w Q ⟨pc+s.pc,data (left n f) s.data⟩ ⟨pc+t.pc,data (left n f) t.data⟩ k :=
  Relocate.lift_run (exit:=fun i => .halt (Fin.castAdd m i)) (left n f)
    (fun _ _ a => place a) go

end DFVS.Flat.Back
