import BackLimit

/-! # A reverse loop with one static insertion site -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg At Segment)
open Relocate (Code)
open Slots (width Words)
open Restoration (other)
open Ascent (slot)
variable {pc q k n len j i h : ℕ} {Q : Code R} {x y : Data R}

def retreat : List (Arg R) := [.bin .sub 55 55 61,.bin .sub 56 56 59]

def rotate : List (Arg R) := [.copy 57 58,.bin .sub 58 63 58]

def reverse : Segment R where
  size := 3+stepFrame.size+4
  code pc :=
    let endPC := pc+3+stepFrame.size+4
    [.branch (.eq 55 62) endPC] ++ Arg.code retreat ++ stepFrame.code (pc+3) ++
      [.branch (.eq 47 60) endPC] ++ Arg.code rotate ++ [.jump pc]
  length pc := by
    simp only [List.length_append,List.length_cons,List.length_nil,Arg.length,Segment.length,
      show retreat.length = 2 from rfl,show rotate.length = 2 from rfl,← Nat.add_assoc]

theorem reverse_good : reverse.Good := by
  intro pc
  unfold reverse
  refine ((((Link.Fixed.append ?_ (Arg.fixed retreat)).append (frame_good _)).append ?_).append
    (Arg.fixed rotate)).append ?_
  all_goals simp [Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]

def after (pc : ℕ) := pc+3+stepFrame.size
def done (pc : ℕ) := after pc+4

structure Loop (Q : Code R) (pc : ℕ) : Prop where
  test : Q[pc]? = some (.branch (.eq 55 62) (done pc))
  dec : At Q (pc+1) (Arg.code retreat)
  exec : At Q (pc+3) (stepFrame.code (pc+3))
  stop : Q[after pc]? = some (.branch (.eq 47 60) (done pc))
  swap : At Q (after pc+1) (Arg.code rotate)
  jump : Q[after pc+3]? = some (.jump pc)

set_option maxRecDepth 8000 in
theorem loop (p : At Q pc (reverse.code pc)) : Loop Q pc := by
  have a := p.left.left.left.left
  have b := p.left.left.left.right
  have c := p.left.left.right.single
  have d := p.left.right
  have e := p.right.single
  simp only [List.length_append,List.length_cons,List.length_nil,Arg.length,Segment.length,
    show retreat.length = 2 from rfl,show rotate.length = 2 from rfl,← Nat.add_assoc] at b c d e
  exact ⟨a.left.single,a.right,b,c,d,e⟩

theorem done_eq (pc : ℕ) : done pc = pc+reverse.size := by
  change pc+3+stepFrame.size+4 = pc+(3+stepFrame.size+4)
  omega

theorem exit (f : Loop Q pc) (c : Cursor x q k n len j 0 h) (w : ℕ) :
    Runs w Q ⟨pc,x⟩ ⟨done pc,x⟩ 1 := by
  have e : (Cond.eq 55 62).Holds x := c.ptr.trans c.start.symm
  refine .single ?_
  unfold Next
  rw [step_branch f.test,if_pos e]

set_option maxRecDepth 8000 in
theorem abort (f : Loop Q pc) (c : Info x q k n len) (bit : x.regs 47 = 0) (w : ℕ) :
    Runs w Q ⟨after pc,x⟩ ⟨done pc,x⟩ 1 := by
  have e : (Cond.eq 47 60).Holds x := bit.trans c.zero.symm
  refine .single ?_
  unfold Next
  rw [step_branch f.stop,if_pos e]

end DFVS.Flat.Back
