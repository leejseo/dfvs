import WalkLive
import WalkRounds
import TicketFields

/-! # Loading a color from the ticket before each write -/
namespace DFVS.Flat.WalkISA.PaintLoop
open Cslib.WordRAM
open Link (Arg Segment)
open TicketPatch (R localWidth joint)
open Induce (Mem)
open Indexed (Mask)
open Slots (width Words)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W X : Mask V} {q K h b c : ℕ}
  {M N T D : Mem} {y z : Data R} {G : Segment R}

variable {p : Profile h b} {u : p.Ticket} {x : Data R} {n m : ℕ}

variable {s r i j a : ℕ} {f : Fin s → Fin r}

structure Labels (q K : ℕ) {s r : ℕ} (f : Fin s → Fin r) (y : Data R) : Prop where
  words : ∀ l : Fin s, y.mem (y.regs 293+1+l.val) = (f l).val
  base : TicketPatch.base q K ≤ y.regs 293
  room : Fits (localWidth q K+2) (y.regs 293+1+s)
  small : s ≤ q
  bits : Fits (localWidth q K) r
  size : y.regs 294 = s
  one : y.regs 295 = 1

def Keep (y z : Data R) :=
  ∀ i : Fin R, i.val < 168 ∨ 288 ≤ i.val ∧ i.val ≠ 292 → z.regs i = y.regs i

theorem Keep.safe (k : Keep y z) : Safe y z := fun i hi => k i (.inl hi)

theorem Keep.trans (l : Keep x y) (r : Keep y z) : Keep x z :=
  fun i hi => (r i hi).trans (l i hi)

theorem Labels.move (l : Labels q K f y) (k : Keep y z)
    (v : Live q K T M D d p u y) (w : Live q K T N D d p u z) : Labels q K f z := by
  have addr := k 293 (.inr (by decide))
  refine ⟨?_,addr.symm ▸ l.base,?_,l.small,l.bits,(k 294 (.inr (by decide))).trans l.size,
    (k 295 (.inr (by decide))).trans l.one⟩
  · intro t
    rw [addr,← l.words t]
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (l.base.trans
      (show y.regs 293 ≤ y.regs 293+1+t.val by omega))
    rw [hj,v.frame.mem,w.frame.mem,TicketPatch.digit_word,TicketPatch.digit_word]
  · rw [addr]; exact l.room

def fetch : List (Arg R) := [.copy 269 292,.bin .add 270 293 295,.bin .add 270 270 292,
  .load 270 270,.const 271 0,.const 272 0,.bin .add 292 292 295]

def command (f : Fin s → Fin r) (j : Fin s) : Job :=
  {kind:=.label,depth:=j.val,size:=(f j).val}

theorem read (v : Live q K T M D d p u y) (l : Labels q K f y)
    (idx : y.regs 292 = j) (lt : j < s) :
    ∃ z, (Segment.assignments fetch).RunsTo (localWidth q K+2) y z 7 ∧
      Live q K T M D d p u z ∧ Keep y z ∧ z.regs 292 = j+1 ∧
      DataAt (command f ⟨j,lt⟩) z := by
  have ok : Arg.Safe (localWidth q K+2) y fetch := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,fetch,Function.update,idx,l.one]
    all_goals repeat' first | apply And.intro | exact l.room.of_le (by omega)
  let z := Arg.eval y fetch
  have k : Keep y z := by
    intro i hi
    apply Arg.away
    simp [fetch,Arg.dest,Fin.ext_iff,TicketPatch.R]
    omega
  have go := Segment.assign ok
  refine ⟨z,go,v.same go (Arg.mem ..) k.safe,k,?_,?_,?_,rfl,rfl⟩
  all_goals simp [z,Arg.eval,fetch,Arg.assign,Arg.dest,Arg.value,Function.update,l.one,idx,command]
  exact l.words ⟨j,lt⟩

end DFVS.Flat.WalkISA.PaintLoop
