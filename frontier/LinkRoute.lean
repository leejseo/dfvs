import LinkDoor

/-! # Branch outcomes in the linked restoration code -/
namespace DFVS.Flat.LinkTrial
open Cslib.WordRAM
open Link (Segment)
open Slots (width)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask diff)
open GuessGuard (status)
variable {V : Type} {d : Indexed.Data V} {q i j g w t a c r : ℕ} {M N A B : Mem}
    {y u v l z : Data 48} {key : V → ℕ} {I Y W : Mask V} {worker : Segment 48}

theorem reject (run : check.RunsTo w y u t) (s : Status u d W I j)
    (e : status d W j I = 0) (worker : Segment 48) :
    (trial worker).RunsTo w y u (t+(1+0)) := by
  have ok : (Cond.eq 31 0).Holds u := (s.result.trans e).trans s.zero.symm
  exact run.seq ((idle _ _).yes _ ok)

theorem direct (run : check.RunsTo w y u t) (s : Status u d W I j)
    (e : status d W j I = 1) (go : (merge 0).RunsTo w u z r) (worker : Segment 48) :
    (trial worker).RunsTo w y z (t+(1+(1+r)+1)) := by
  have ok : (Cond.eq 31 1).Holds u := (s.result.trans e).trans s.one.symm
  have nz : ¬(Cond.eq 31 0).Holds u := by
    change u.regs 31 ≠ u.regs 0; rw [s.result,e,s.zero]; decide
  exact run.seq ((go.yes _ ok).no _ nz)

theorem forward (run : check.RunsTo w y u t) (s : Status u d W I j)
    (e : status d W j I ≠ 0) (f : status d W j I ≠ 1)
    (setup : outgoing.RunsTo w u v a) (body : worker.RunsTo w v l c)
    (finish : incoming.RunsTo w l z r) :
    (trial worker).RunsTo w y z (t+(1+(1+(a+c+r)+1)+1)) := by
  have nz : ¬(Cond.eq 31 0).Holds u := by
    change u.regs 31 ≠ u.regs 0; rwa [s.result,s.zero]
  have ne : ¬(Cond.eq 31 1).Holds u := by
    change u.regs 31 ≠ u.regs 1; rwa [s.result,s.one]
  exact run.seq ((((setup.seq body).seq finish).no _ ne).no _ nz)

structure Responds (q : ℕ) (M C : Mem) (x : Option (Mask V)) (v l : Data 48) : Prop where
  mem : l.mem = pair (width q) M C
  bit : l.regs 31 = LinkTrial.bit x
  base : l.regs 34 = 2^width q
  zero : l.regs 35 = 0
  frame : Keeps v l

structure Done (q : ℕ) (N C : Mem) (x : Option (Mask V)) (y z : Data 48) : Prop where
  mem : z.mem = pair (width q) N C
  bit : z.regs 31 = LinkTrial.bit x
  frame : Keeps y z

variable [DecidableEq V] [Fintype V]

def answer (d : Indexed.Data V) (W I : Mask V) (j : ℕ) :=
  (d.tryGuess Indexed.oracleFree W j I).val

def ticks (d : Indexed.Data V) (I : Mask V) :=
  2*(GuessGuard.ram d+LinkTransfer.time d I+GuessUnion.cost d)+67

theorem simple (hd : d.Valid) (W I : Mask V) (j : ℕ) :
    bit (answer d W I j) =
      if status d W j I = 0 then 0 else
      if status d W j I = 1 then 1 else
        bit ((d.isolate I).val.disjoint (diff W I) (j-(d.card I).val)).val := by
  rw [answer,(GuessGuard.agreement d W j I hd).1,GuessGuard.residual,GuessGuard.resume]
  split
  · rfl
  split
  · rfl
  simp only [Indexed.Code.val_bind,Indexed.oracleFree]
  cases ((d.isolate I).val.disjoint (diff W I) (j-(d.card I).val)).val <;> rfl

end DFVS.Flat.LinkTrial
