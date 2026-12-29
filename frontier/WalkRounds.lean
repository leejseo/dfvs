import WalkRepeat

/-! # A sequence of complete iterations before the last test -/
namespace DFVS.Flat.Link.Segment
open Cslib.WordRAM

inductive Rounds {R : ℕ} (A : Segment R) (c : Cond R) (w : ℕ) : Data R → Data R → ℕ → Prop
  | nil (y : Data R) : Rounds A c w y y 0
  | step {y z : Data R} {n : ℕ} (test : ¬c.Holds y) (r : A.RunsTo w y z n) :
      Rounds A c w y z (n+2)
  | trans {x y z : Data R} {n m : ℕ} (l : Rounds A c w x y n) (r : Rounds A c w y z m) :
      Rounds A c w x z (n+m)

variable {R w t n : ℕ} {A : Segment R} {y z x : Data R} {c : Cond R}

theorem Rounds.join (s : Rounds A c w y z n)
    (r : (repeatUntil c A).RunsTo w z x t) :
    (repeatUntil c A).RunsTo w y x (n+t) := by
  induction s generalizing t with
  | nil => simpa using r
  | step test a => exact a.again test r
  | trans _ _ l u => rw [Nat.add_assoc]; exact l (u r)

theorem Rounds.done (s : Rounds A c w y z n) (h : c.Holds z) :
    (repeatUntil c A).RunsTo w y z (n+1) := s.join (RunsTo.stop _ h)

end DFVS.Flat.Link.Segment
