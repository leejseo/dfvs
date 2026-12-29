import BackBudget

/-! # All passes through the saved graphs -/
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
theorem tries (p : Trial Q pc) (hn : Keys.Names key q) (hq : 0 < q)
    (hk : k ≤ q) (b : 2*k+1 ≤ K) (hj : j ≤ k)
    (a : Restoration.Attempts q key F j M N t)
    (c : Info x q k n F.length) (u : x.regs 54 = 0)
    (hl : F.length ≤ q) (uf : Uniform n F) (globalK : x.regs 51 = K)
    (mem : x.mem = pair (width q) M A) (ha : Words (width q) A) :
    ∃ z B m, Trace key q Q (passSite pc) K ⟨pc,x⟩ ⟨atTest pc,z⟩ m ∧
      z.mem = pair (width q) N B ∧ Words (width q) B ∧
      Tested q k n F.length j (Restoration.bank q F) K (trials F j).1 z ∧
      m ≤ 14*t+10 := by
  induction a with
  | first go =>
    obtain ⟨z,B,m,r,e,w,res,le⟩ :=
      ascend p.body hn hq (by omega) go c u hl uf globalK mem ha
    exact ⟨_,_,_,r,e,w,tested res,by omega⟩
  | @more j t cost M T N _ fail go ih =>
    obtain ⟨y,B,m,r,e,w,res,le⟩ := ih (by omega) mem
    have zero : y.regs 47 = 0 := by rw [res.reply,fail]; rfl
    obtain ⟨z,again,s,v,g,k'⟩ := retry p res.info hj hk (res.trial fail) zero
    obtain ⟨l,C,b,tail,em,wc,out,fee⟩ := ascend p.body hn hq (by omega) go s v hl uf
      (g.trans res.globalK) (k'.trans e) w
    rw [trials,fail]
    exact ⟨_,_,_,r.seq (.seq (.code again) tail),em,wc,tested out,by omega⟩
  | stop _ ok ih =>
    obtain ⟨y,B,m,r,e,w,res,le⟩ := ih (by omega) mem
    rw [ok] at res
    rw [trials,ok]
    exact ⟨_,_,_,r,e,w,⟨res.info,by simp,res.globalK,res.reply,res.addr⟩,by omega⟩

set_option maxRecDepth 8000 in
omit [Fintype V] [DecidableEq V] in
theorem exitTest {o : Option (Mask V)} (p : Trial Q pc) (r : Tested q k n len k h K o x) :
    ∃ m ≤ 2, Runs (width q+1) Q ⟨atTest pc,x⟩ ⟨pc+attempts.size,x⟩ m := by
  rw [show pc+attempts.size = atTest pc+4 from (Nat.add_assoc pc pass.size 4).symm]
  cases o with
  | some _ =>
    have yes : (Cond.eq 47 61).Holds x := r.reply.trans r.info.one.symm
    refine ⟨1,by omega,.single ?_⟩
    unfold Next; rw [step_branch p.hit,if_pos yes]
  | none =>
    have no : ¬(Cond.eq 47 61).Holds x := by
      change x.regs 47 ≠ x.regs 61; rw [r.reply,r.info.one]; exact Nat.zero_ne_one
    have yes : (Cond.eq 54 49).Holds x := (r.trial rfl).trans r.info.budget.symm
    have a : Next (width q+1) Q ⟨atTest pc,x⟩ ⟨atTest pc+1,x⟩ := by
      unfold Next; rw [step_branch p.hit,if_neg no]
    refine ⟨2,le_rfl,.tail _ _ _ _ (.single a) ?_⟩
    unfold Next; rw [step_branch p.last,if_pos yes]

end DFVS.Flat.Back
