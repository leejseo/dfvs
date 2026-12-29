import TicketService
import BackTrace

/-! # Replacing a halt of the restoration controller by the entire enumerator -/
namespace DFVS.Flat.TicketBack
open Cslib.WordRAM Link
open TicketPatch (R Code localWidth)
open Slots (Words width)
open WorkMemory (pair)
open Induce (Mem)

def lane : Layout 64 R := Layout.low (by decide)

def port (pc : ℕ) (A : Segment 64) := pc+1 + 2*A.size+1
def site (pc : ℕ) (A : Segment 64) := port pc A+1
def back (pc : ℕ) (A : Segment 64) (G : Segment R) := site pc A + (TicketPatch.block G).size

def code (A : Segment 64) (offset : ℕ) (G : Segment R) (pc : ℕ) : Code :=
  [.op (.const 64 0)] ++
  (compile lane (pc+1) (port pc A) (A.code 0) ++
    ([.jump (back pc A G+2),.op (.copy 64 51)] ++
      ((TicketPatch.block G).code (site pc A) ++
        [.op (.const 64 0),.jump (loc (pc+1) (offset+1))])))

def block (A : Segment 64) (offset : ℕ) (G : Segment R) : Segment R where
  size := 1+(2*A.size+(2+((TicketPatch.block G).size+2)))
  code := code A offset G
  length pc := by
    unfold code
    rw [List.length_append,List.length_append,Link.length,A.length,
      List.length_append,List.length_append,Segment.length]
    rfl

variable {A : Segment 64} {G : Segment R} {Q : Code} {pc offset q K : ℕ}

theorem block_size (A : Segment 64) (offset : ℕ) (G : Segment R) :
    (block A offset G).size = 2*A.size+1376+G.size := by
  unfold block
  simp only [TicketPatch.size]
  omega

theorem block_good (ha : A.Good) (hg : G.Good) : (block A offset G).Good := by
  intro pc
  have start : Fixed (r := R) [.op (.const 64 0)] := by
    simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]
  have mid : Fixed (compile lane (pc+1) (port pc A) (A.code 0)) :=
    ⟨randFree _ _ _ (ha 0).1,noWidth _ _ _ (ha 0).2⟩
  have jumps : Fixed (r := R) [.jump (back pc A G+2),.op (.copy 64 51)] := by
    simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]
  have endCode : Fixed (r := R) [.op (.const 64 0),.jump (loc (pc+1) (offset+1))] := by
    simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]
  exact start.append (mid.append (jumps.append ((TicketPatch.block_good hg _).append endCode)))

structure Placed (Q : Code) (pc : ℕ) (A : Segment 64) (offset : ℕ) (G : Segment R) : Prop where
  init : Q[pc]? = some (.op (.const 64 0))
  link : Linked lane (pc+1) (port pc A) (A.code 0) Q
  finish : Q[loc (pc+1) A.size]? = some (.jump (back pc A G+2))
  input : Q[port pc A]? = some (.op (.copy 64 51))
  atCall : At Q (site pc A) ((TicketPatch.block G).code (site pc A))
  clear : Q[back pc A G]? = some (.op (.const 64 0))
  resume : Q[back pc A G+1]? = some (.jump (loc (pc+1) (offset+1)))

theorem placed (h : At Q pc ((block A offset G).code pc)) : Placed Q pc A offset G := by
  change At Q pc (_ ++ (_ ++ (_ ++ (_ ++ _)))) at h
  have go := h.right
  have p := go.right
  rw [Link.length,A.length] at p
  have z := p.right.right
  rw [Segment.length] at z
  exact ⟨h.left.single,go.left.linked,p.left.cons.1,p.left.cons.2.single,p.right.left,
    z.cons.1,z.cons.2.single⟩

def W (q K : ℕ) := localWidth q K+2

structure Aligned (q K : ℕ) (D : Mem) (x : Data 64) (y : Data R) : Prop where
  regs : ∀ i : Fin 64, y.regs (Fin.castAdd 232 i) = x.regs i
  base : y.regs 64 = 0
  mem : y.mem = pair (localWidth q K+1) x.mem D

theorem widen (q K : ℕ) : width q+1 ≤ W q K := by unfold W localWidth; omega

variable {D : Mem} {x : Data 64} {s t : State 64} {y z : Data R} {n : ℕ}

theorem Aligned.view (a : Aligned q K D x y) : View lane (width q+1) 0 x y := by
  refine ⟨a.regs,a.base,?_⟩
  intro i hi
  rw [a.mem,Nat.zero_add]
  exact WorkMemory.low (hi.mono (by unfold localWidth; omega))

theorem Placed.code (atPC : Placed Q pc A offset G)
    (ha : A.Good) (a : Aligned q K D s.data y) (hs : s.data.Bounded (width q+1))
    (go : Runs (width q+1) (A.code 0) s t n) :
    ∃ z, Runs (W q K) Q ⟨loc (pc+1) s.pc,y⟩ ⟨loc (pc+1) t.pc,z⟩ (2*n) ∧
      Aligned q K D t.data z := by
  have room : 0+2^(width q+1) ≤ 2^W q K := by
    rw [Nat.zero_add]; exact Nat.pow_le_pow_right Nat.two_pos (widen ..)
  obtain ⟨z,tr,v,fr⟩ := atPC.link.runs room (ha 0).2 hs a.view go
  refine ⟨z,tr,v.regs,v.base,?_⟩
  funext i
  by_cases lo : Fits (width q+1) i
  · have h := v.mem i lo
    rw [Nat.zero_add] at h
    rw [h,WorkMemory.low (lo.mono (by unfold localWidth; omega))]
  have hi : 2^(width q+1) ≤ i := Nat.le_of_not_gt lo
  rw [fr.mem i (.inr (by omega)),a.mem]
  unfold pair
  split
  · exact (source_outside hs go hi).symm
  · rfl

end DFVS.Flat.TicketBack
