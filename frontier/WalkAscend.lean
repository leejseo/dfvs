import WalkAscendScan

/-! # Computing the level and anchor of the next sweep instruction -/
namespace DFVS.Flat.WalkISA.Ascend
open Cslib.WordRAM Finset
open Link (Arg Segment At)
open TicketPatch (R)
open TicketQuery (Record locator locate_query locator_good)
variable {h b i j k a c w t : ℕ} {p : Profile h b} {cur : Cursor} {y z x : Data R}

def first : List (Arg R) := [.const 260 0,.copy 261 289,.copy 277 289]
def last : List (Arg R) := [.const 290 1,.bin .sub 288 260 290,.const 290 0]
def climb := (Segment.assignments first).seq (scan.seq (Segment.assignments last))
def head := Segment.repeatUntil (.eq 290 64) climb

def ask : List (Arg R) := [.copy 260 288,.copy 261 289]
def finish := (Segment.assignments ask).seq
  (locator.seq (Segment.assignments [.copy 291 279]))

def program := head.seq finish

theorem good : program.Good := by
  have a := (Segment.assignments_good first).seq (scan_good.seq (Segment.assignments_good last))
  have b := (Segment.assignments_good ask).seq
    (locator_good.seq (Segment.assignments_good [.copy 291 279]))
  exact (Segment.Good.repeatUntil _ a).seq b

theorem run_head (f : Record p w y) (hy : y.Bounded w) (flag : y.regs 64 = 0)
    (ha : a ∈ starts p.H p.r i) (e : Entry p i (stop p.H p.r i a) cur)
    (s : Holds y cur) :
    ∃ z n, head.RunsTo w y z n ∧ n ≤ 104*weight h i+10 ∧ Kept y z ∧
      z.regs 288 = i ∧ z.regs 289 = stop p.H p.r i a ∧ z.regs 290 = 0 := by
  cases e with
  | direct =>
    obtain ⟨v,c,r⟩ := s
    have done : (Cond.eq 290 64).Holds y := r.trans flag.symm
    exact ⟨y,1,.stop climb done,by omega,.refl _,v,c,r⟩
  | seek high d hd lo lt =>
    obtain ⟨c,r⟩ := s
    have go : ¬(Cond.eq 290 64).Holds y := by
      change y.regs 290 ≠ y.regs 64
      rw [flag,r]; decide
    have init : Arg.Safe w y first := ⟨fits_zero _,trivial,trivial,trivial⟩
    have start := Segment.assign init
    have g : Kept y (Arg.eval y first) := assign (by simp [first,Arg.dest]; decide)
    have up := (above ha (.seek high d hd lo lt)).2
    obtain ⟨z,n,run,l,k,lev,eq⟩ := run_scan (j:=0) (k:=i)
      (g.next f) ((start (At.whole _)).bounded hy) rfl c c c (legal ha)
      (by omega) (fun _ h => lower ha (by omega)) (by rw [Nat.zero_add]; exact up)
    have one := hy.1 110
    rw [f.levels_eq] at one
    have ok : Arg.Safe w z last := by
      simp [last,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,lev]
      exact ⟨one.of_le (by omega),one.of_le high.le⟩
    have kg : Kept y (Arg.eval z last) :=
      (g.trans k).trans (assign (by simp [last,Arg.dest]; decide))
    have done : (Cond.eq 290 64).Holds (Arg.eval z last) :=
      ((kg.regs 64 (by decide)).trans flag).symm
    have trace : climb.RunsTo w y (Arg.eval z last) (3+(n+3)) :=
      start.seq (run.seq (Segment.assign ok))
    refine ⟨_,_,trace.again go (.stop climb done),?_,kg,?_,eq,rfl⟩
    · unfold weight
      omega
    change z.regs 260 - 1 = i
    omega

theorem execute (f : Record p w y) (hy : y.Bounded w) (flag : y.regs 64 = 0)
    (hi : i ≤ levels p.H) (ha : a ∈ starts p.H p.r i) (e : Entry p i (stop p.H p.r i a) cur)
    (s : Holds y cur) :
    ∃ z n, program.RunsTo w y z n ∧ n ≤ 220*weight h i ∧ z.mem = y.mem ∧
      (∀ r : Fin R, r.val < 260 ∨ 291 < r.val → z.regs r = y.regs r) ∧
      z.regs 288 = i ∧ z.regs 289 = stop p.H p.r i a ∧ z.regs 290 = 0 ∧ z.regs 291 = a := by
  obtain ⟨x,n,go,l,k,v,c,r⟩ := run_head f hy flag ha e s
  have safe : Arg.Safe w x ask := ⟨trivial,trivial,trivial⟩
  have g : Kept y (Arg.eval x ask) := k.trans (assign (by simp [ask,Arg.dest]; decide))
  have bound := ((go.seq (Segment.assign safe)) (At.whole _)).bounded hy
  obtain ⟨z,m,t,out,a',_⟩ := locate_query (g.next f) bound (i:=i) (j:=stop p.H p.r i a)
    v c hi (legal ha)
  rw [left ha] at a'
  have cp : Arg.Safe w z [.copy 291 279] := ⟨trivial,trivial⟩
  have kept : Kept y (Arg.eval z [.copy 291 279]) :=
    (g.trans (kept_live out)).trans (assign (by simp [Arg.dest]; decide))
  refine ⟨_,_,go.seq ((Segment.assign safe).seq (t.seq (Segment.assign cp))),?_,kept.mem,kept.regs,
    (out.frame 288 (by decide)).trans v,(out.frame 289 (by decide)).trans c,
    (out.frame 290 (by decide)).trans r,a'⟩
  change n + (2+(m+1)) ≤ _
  have up := out.time
  have : h+1 ≤ weight h i := Nat.le_mul_of_pos_left _ (Nat.succ_pos i)
  omega

end DFVS.Flat.WalkISA.Ascend
