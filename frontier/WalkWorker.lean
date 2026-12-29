import WalkVote

/-! # Substitution of the scheduled proposal and the final test -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Link (Arg Segment)
open TicketPatch (R localWidth joint)
open Induce (Mem)
open Indexed (Mask)
open Slots (width Words)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W X : Mask V} {q K h b c : ℕ}
  {M N T D : Mem} {y z : Data R} {G : Segment R}

def worker (G : Segment R) := G.seq vote

theorem worker_good (h : G.Good) : (worker G).Good := h.seq vote_good

theorem charge {f n t m l : ℕ} (pos : 1 ≤ f) (price : n+200*l ≤ 200*f)
    (steps : t ≤ c*(n+f+1)) (checked : m ≤ 112+2*(200*l)) :
    t+m ≤ (c*202+512)*f := by
  have h₁ := steps.trans (Nat.mul_le_mul_left _ (show n+f+1 ≤ 202*f by omega))
  have h₂ : m ≤ 512*f := by omega
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add h₁ h₂

variable [Fintype V] [DecidableEq V]

theorem Sweep.implements (sweep : Sweep G q K c) :
    TicketBack.Implements (worker G) q K (c*202+512) := by
  intro V _ _ key H X h b T F limit B C s y x p u args win loaded test _ hy
  let r : Branch h b := ⟨p,u⟩
  have frame : Frame q K h b T B s.data.mem H y := by
    refine ⟨win.mem,?_,?_,?_,?_,?_,?_,?_,limit,test.volume,test.vertices,test.budget,
      fun i => (test.initial.words i).mono (fits q K)⟩
    all_goals rw [win.saved _ (by decide)]
    · exact args.cap
    · exact args.verts
    · exact args.wordSize
    · exact args.arcs
    · exact args.budget
    · exact args.count
    · exact args.address
  have off : y.regs 166 = TicketPatch.base q K := win.atBase
  have ptr : y.regs 166 ≤ y.regs 67 := by rw [off,win.pointer]; omega
  obtain ⟨A,P,n,planned,steps,checked,price⟩ := test.certified
  obtain ⟨a,t,run,le,ready,keep⟩ := sweep frame loaded win.flag off ptr hy planned steps
  obtain ⟨z,m,g,l,post⟩ := vote_run ready test.valid checked
  refine ⟨z,t+m,charge (Nat.succ_pos _) price le l,run.seq g,post.mem,?_,?_⟩
  · simp only [Indexed.Data.visit,Indexed.Code.val_bind]
    exact post.flag
  · intro i hi ne
    exact (post.keep i hi ne).trans (keep i hi)

end DFVS.Flat.WalkISA
