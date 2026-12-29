import WalkLive
import WalkAscend
import TicketAddress

/-! # Register conventions within one split -/
namespace DFVS.Flat.WalkISA.NodeLoop
open Cslib.WordRAM
open Link (Arg Segment)
open TicketPatch (R localWidth)
open Induce (Mem)
open Finset

variable {V : Type} {d : Indexed.Data V} {q K h b i a n m k w : ℕ}
  {M N T D P : Mem} {y z x : Data R} {job : Job}
  {p : Profile h b} {u : p.Ticket} {t : RamTicket.Meta p}
  {A B : Segment R}

def Preserved (y z : Data R) :=
  ∀ r : Fin R, r.val < 168 ∨ 288 ≤ r.val → z.regs r = y.regs r

theorem Preserved.safe (g : Preserved y z) : Safe y z := fun i f => g i (.inl f)

theorem Preserved.trans (l : Preserved x y) (r : Preserved y z) : Preserved x z :=
  fun i h => (r i h).trans (l i h)

theorem Preserved.ofAway (a : Away y z) : Preserved y z := fun i h =>
  a i (by unfold kept; omega)

theorem Preserved.query (a : TicketQuery.Live w h y z n) : Preserved y z :=
  fun i hi => a.frame i (by omega)

theorem Preserved.refl (y : Data R) : Preserved y y := fun _ _ => rfl

theorem fixed {l : List (Arg R)} (y : Data R)
    (e : ∀ a ∈ l, 168 ≤ a.dest.val ∧ a.dest.val < 288) : Preserved y (Arg.eval y l) := by
  intro r hi
  apply Arg.away
  rintro j hj rfl
  have := e j hj
  omega

theorem lift (g : Live q K T M D d p u y) (l : List (Arg R))
    (ok : Arg.Safe (localWidth q K+2) y l)
    (e : ∀ a ∈ l, 168 ≤ a.dest.val ∧ a.dest.val < 288) :
    Live q K T M D d p u (Arg.eval y l) ∧ Preserved y (Arg.eval y l) :=
  ⟨g.same (Segment.assign ok) (Arg.mem _ _) (fixed _ e).safe, fixed _ e⟩

theorem word (g : Live q K T M D d p u y) {j : ℕ} (e : j ≤ h+b) :
    Fits (localWidth q K) j :=
  (RadixStep.small (Nat.le_refl (RamTicket.wordBits h b)) (by omega : j ≤ h+b+3)).mono
    (by have := g.frame.limit; unfold localWidth RamTicket.wordBits; omega)

theorem rank (g : Live q K T M D d p u y) {j : ℕ} (e : RamTicket.Fits h b j) :
    Fits (localWidth q K) j :=
  Fits.mono e (by have := g.frame.limit; unfold localWidth RamTicket.wordBits; omega)

def invoke (l : List (Arg R)) (op : Kind) := (Segment.assignments l).seq (dispatch op)

theorem invoke_good (l : List (Arg R)) (op : Kind) : (invoke l op).Good :=
  (Segment.assignments_good _).seq (dispatch_good op)

theorem invoke_run (g : Live q K T M D d p u y) (l : List (Arg R))
    (ok : Arg.Safe (localWidth q K+2) y l)
    (e : ∀ a ∈ l, 168 ≤ a.dest.val ∧ a.dest.val < 288)
    (input : DataAt job (Arg.eval y l)) (s : Small (localWidth q K) job)
    (go : Acts q h b d M N job n) :
    ∃ z t, (invoke l job.kind).RunsTo (localWidth q K+2) y z t ∧
      t ≤ l.length+108+2*n ∧ Live q K T N D d p u z ∧ Preserved y z := by
  obtain ⟨s₀,fr⟩ := lift g l ok e
  obtain ⟨z,t,r,le,f,c⟩ := s₀.dispatch input s go
  exact ⟨z,_,(Segment.assign ok).seq r,by omega,f,fr.trans (.ofAway c)⟩

def blank : List (Arg R) := [.copy 269 64,.copy 270 64,.copy 271 64,.copy 272 64]

set_option maxHeartbeats 650000 in
theorem blank_run (g : Live q K T M D d p u y) (op : Kind)
    (go : Acts q h b d M N {kind:=op} n) :
    ∃ z t, (invoke blank op).RunsTo (localWidth q K+2) y z t ∧
      t ≤ 112+2*n ∧ Live q K T N D d p u z ∧ Preserved y z := by
  have bound : Fits (localWidth q K) 0 := Nat.two_pow_pos _
  exact invoke_run (job:={kind:=op}) g blank (by simp [blank,Arg.Safe,Arg.safe])
    (by simp [blank,Arg.dest,TicketPatch.R])
    ⟨g.flag,g.flag,g.flag,g.flag⟩ ⟨bound,bound,bound,bound⟩ go

end DFVS.Flat.WalkISA.NodeLoop
