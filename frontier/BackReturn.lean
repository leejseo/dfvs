import BackTries

/-! # The final branch and the answer bank at seven times capacity -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Segment At)
open Relocate (Code)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
open Restoration (other flag Frames bank unwind trials)
variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
    {q k h len i j pc t n K : ℕ} {key : V → ℕ} {v : V} {x y z : Data R}
    {M N T A : Mem} {X : Mask V} {Q : Code R} {F : Frames V}

def returnArgs : List (Arg R) := [.copy 17 57,.const 18 7,.bin .mul 18 18 48]

def transfer := Segment.choose (.eq 47 60) empty ((Segment.assignments returnArgs).seq copy)

theorem transfer_good : transfer.Good := .choose _ (Segment.assignments_good _)
  ((Segment.assignments_good _).seq copy_good)

omit [Fintype V] [DecidableEq V] in
theorem send {o : Option (Mask V)} (r : Tested q k d.vs.length len k h K o x)
    (mem : x.mem = pair (width q) M A) (hv : d.vol ≤ q) (hw : Words (width q) M)
    (hh : h = 0 ∨ h = q ∨ h = 2*q)
    (t : Restoration.Transfer q M N key d o h) :
    ∃ z n, transfer.RunsTo (width q+1) x z n ∧ z.mem = pair (width q) N A ∧
      z.regs 47 = Accumulator.flag o ∧ n ≤ 2*Restoration.deliverTime d+18 := by
  cases o with
  | none =>
    change N = M at t
    subst N
    have eq : (Cond.eq 47 60).Holds x := r.reply.trans r.info.zero.symm
    exact ⟨_,_,(idle _ _).yes _ eq,mem,r.reply,by omega⟩
  | some Y =>
    have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
    have hi := (WorkTransfer.room hq).mono (Nat.le_succ _)
    have neq : ¬(Cond.eq 47 60).Holds x := by
      change x.regs 47 ≠ x.regs 60
      rw [r.reply,r.info.zero]; exact Nat.one_ne_zero
    have ok : Arg.Safe (width q+1) x returnArgs := by
      simp [Arg.Safe,Arg.safe,Arg.assign,Arg.value,Arg.dest,Function.update,returnArgs,r.info.cap]
      exact ⟨hi.of_le (by omega),hi.of_le (by omega)⟩
    have f : Keep x (Arg.eval x returnArgs) := Keep.assign (by decide)
    have info := r.info.change (y:=Arg.eval x returnArgs) fun i b => f i (by omega)
    have ht : (Arg.eval x returnArgs).regs 18 = 7*q := by
      simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,Function.update,returnArgs,r.info.cap]
    obtain ⟨z,run,m,v,_⟩ := scatter info ((Arg.mem _ _).trans mem) hv hw
      (r.addr rfl) ht (by omega) le_rfl t
    refine ⟨_,_,((Segment.assign ok).seq run).no _ neq,m,v,?_⟩
    rw [show returnArgs.length = 3 from rfl]
    omega

def reverseSearch := attempts.seq transfer

theorem search_good : reverseSearch.Good := attempts_good.seq transfer_good

set_option maxRecDepth 8000 in
theorem search (p : At Q pc (reverseSearch.code pc)) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hk : k ≤ q) (b : 2*k+1 ≤ K)
    (a : Restoration.Attempts q key F k M T t)
    (c : Info x q k d.vs.length F.length) (u : x.regs 54 = 0)
    (hl : F.length ≤ q) (uf : Uniform d.vs.length F) (globalK : x.regs 51 = K)
    (mem : x.mem = pair (width q) M A) (ha : Words (width q) A) (wt : Words (width q) T)
    (out : Restoration.Transfer q T N key d (trials F k).1 (Restoration.bank q F)) :
    ∃ z B m, Trace key q Q (passSite pc) K ⟨pc,x⟩ ⟨pc+reverseSearch.size,z⟩ m ∧
      z.mem = pair (width q) N B ∧ Words (width q) B ∧
      z.regs 47 = Accumulator.flag (trials F k).1 ∧
      m ≤ 14*t+2*Restoration.deliverTime d+30 := by
  obtain ⟨s,e⟩ := Segment.split p
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  obtain ⟨y,B,m,r,v,w,res,le⟩ := tries (trial s) hn hq hk b le_rfl a c u hl uf globalK mem ha
  obtain ⟨l,l₂,done⟩ := exitTest (trial s) res
  obtain ⟨z,o,t,h,bit,fee⟩ := send res v hv wt (Restoration.bank_range q F) out
  refine ⟨_,_,_,r.seq (.code (done.trans (t e))),h,w,bit,by omega⟩

end DFVS.Flat.Back
