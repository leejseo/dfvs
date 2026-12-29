import WalkISAState
import WalkISAThin
import WalkISAShade

/-! # The fixed graph operations of the sweep -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open ResidentISA (Header Keep)
open Indexed (Mask)
open LinkGate (Addr low high)
open Induce (Mem)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ}
  {q h b i a j k n p s t w : ℕ} {M N P : Mem} {x y z : Data 108} {X : Mask V}

def write (r : Fin 108) : Segment 108 where
  size := 1
  code _ := [.op (.store 1 r)]
  length _ := rfl

theorem write_good (r : Fin 108) : (write r).Good := by
  intro u
  simp [write,Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth]

def feed :=
  (Segment.assignments ([.bin .add 1 101 94] : List (Arg 108))).seq
    (Segment.choose (.lt 94 102) (write 94) (write 102))

theorem feed_good : feed.Good :=
  (Segment.assignments_good _).seq (Segment.Good.choose _ (write_good _) (write_good _))

def put (x : Data 108) (v : ℕ) : Data 108 := ⟨x.regs,Function.update x.mem (x.regs 1) v⟩

theorem write_run (r : Fin 108) : (write r).RunsTo w x (put x (x.regs r)) 1 := by
  intro Q pc at₀
  exact .single (step_op (s:=⟨pc,x⟩) at₀.single rfl)

theorem feed_run (hq : y.regs 94 = q) (hi : y.regs 101 = i) (hj : y.regs 102 = j)
    (fit : Fits w (i+q)) :
    ∃ z t, feed.RunsTo w y z t ∧ z.mem = Function.update y.mem (i+q) (min q j) ∧ t ≤ 4 := by
  let args : List (Arg 108) := [.bin .add 1 101 94]
  have ok : Arg.Safe w y args := by simp [args,Arg.Safe,Arg.safe,Arg.value,hq,hi,fit]
  let u := Arg.eval y args
  have eq : u.regs 1 = i+q := by
    simp [u,args,Arg.eval,Arg.assign,Arg.value,Arg.dest,hq,hi,Function.update]
  have l : u.regs 94 = q := hq
  have r : u.regs 102 = j := hj
  by_cases e : q < j
  · have yes : (Cond.lt 94 102).Holds u := by change u.regs 94 < u.regs 102; omega
    refine ⟨_,_,(Segment.assign ok).seq ((write_run _).yes (write 102) yes),?_,by decide⟩
    change Function.update y.mem (u.regs 1) (u.regs 94) = _; rw [eq,l,min_eq_left e.le]
  have no : ¬(Cond.lt 94 102).Holds u := by change ¬u.regs 94 < u.regs 102; omega
  refine ⟨_,_,(Segment.assign ok).seq ((write_run _).no (write 94) no),?_,by decide⟩
  change Function.update y.mem (u.regs 1) (u.regs 102) = _; rw [eq,r,min_eq_right (le_of_not_gt e)]

def activate (src : ℕ) := (gate .inter (low 21) (low src) (high 0)).seq
  (copy (high 0) (low 23))

inductive Kind where
  | init | root | inner | thinRoot | thinNext | plain | nested | take | choose | label
  | color | remove | done
  deriving DecidableEq

def Kind.block : Kind → Segment 108
  | .init => start
  | .root => copy (low 14) (low 22)
  | .inner => tint false
  | .thinRoot => thin 14
  | .thinNext => thin 7
  | .plain => activate 14
  | .nested => activate 7
  | .take => copy (low 23) (low 0)
  | .choose => ResidentISA.block true
  | .label => feed
  | .color => tint true
  | .remove => (ResidentISA.block false).seq retire
  | .done => finish

theorem Kind.good (kind : Kind) : kind.block.Good := by
  cases kind with
  | init => exact start_good
  | root => exact copy_good _ _
  | inner => exact tint_good _
  | thinRoot => exact thin_good _
  | thinNext => exact thin_good _
  | plain => exact (gate_good _ _ _ _).seq (copy_good _ _)
  | nested => exact (gate_good _ _ _ _).seq (copy_good _ _)
  | take => exact copy_good _ _
  | choose => exact ResidentISA.good true
  | label => exact feed_good
  | color => exact tint_good _
  | remove => exact (ResidentISA.good false).seq retire_good
  | done => exact finish_good

structure Job where
  kind : Kind
  depth : ℕ := 0
  size : ℕ := 0
  rank : ℕ := 0
  arg : ℕ := 0

structure Input (y : Data 108) (d : Indexed.Data V) (q h b : ℕ) (u : Job) : Prop
    extends Header y d q where
  terminals : y.regs 99 = h
  budget : y.regs 100 = b
  depth : y.regs 101 = u.depth
  size : y.regs 102 = u.size
  rank : y.regs 103 = u.rank
  arg : y.regs 104 = u.arg
  zero : y.regs 107 = 0

def wide (q h b : ℕ) := max (width q+2) (RamTicket.wordBits h b+3)

def Acts (q h b : ℕ) (d : Indexed.Data V) (M N : Mem) (u : Job) (bill : ℕ) :=
  ∀ ⦃w : ℕ⦄ ⦃y : Data 108⦄, wide q h b ≤ w → y.Bounded w → y.mem = M → Input y d q h b u →
    ∃ z t, u.kind.block.RunsTo w y z t ∧ z.mem = N ∧ t+1 ≤ bill

inductive Steps (q h b : ℕ) (d : Indexed.Data V) : Mem → Mem → List Job → ℕ → Prop where
  | skip (M : Mem) : Steps q h b d M M [] 0
  | step {M N : Mem} {u : Job} {t : ℕ} (a : Acts q h b d M N u t) :
      Steps q h b d M N [u] t
  | seq {M P N : Mem} {A B : List Job} {n t : ℕ}
      (l : Steps q h b d M P A n) (r : Steps q h b d P N B t) :
      Steps q h b d M N (A++B) (n+t)

theorem narrow (hw : wide q h b ≤ w) : width q ≤ w := by
  unfold wide at hw; omega

theorem simple {u : Job} (go : On u.kind.block q d M N t) :
    Acts q h b d M N u (t+1) := by
  intro w y hw hy m a
  obtain ⟨z,g,f⟩ := go a.toHeader (narrow hw) hy m
  exact ⟨z,_,g.trace,f,le_rfl⟩

end DFVS.Flat.WalkISA
