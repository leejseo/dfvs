import BackApply

/-! # The full insertion call, including argument passing -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Segment At)
open Relocate (Code)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
open Restoration (other flag)
open Ascent (slot)
variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
    {q k h len i j pc t : ℕ} {key : V → ℕ} {v : V} {x : Data R}
    {M N A : Mem} {X : Mask V} {Q : Code R}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem applyFrame {K : ℕ} (p : At Q pc (stepFrame.code pc))
    (c : Cursor x q k d.vs.length len j i h) (mem : x.mem = pair (width q) M A)
    (ha : Words (width q) A) (kn : Keys.Names key q)
    (hi : i ≤ q) (hh : h = 0 ∨ h = q ∨ h = 2*q)
    (globalK : x.regs 51 = K) (lim : (d.card (Reinsert.enlarged d X v)).val+j ≤ K)
    (a : Restoration.Applied q key i h j M N d X v t) :
    ∃ z C n, Trace key q Q (workerSite pc) K ⟨pc,x⟩ ⟨pc+stepFrame.size,z⟩ n ∧
      z.mem = pair (width q) N C ∧ Words (width q) C ∧ Keep x z ∧
      z.regs 47 = Accumulator.flag (Restoration.insert d X v j).1 ∧ n ≤ 12*t := by
  obtain ⟨T,prep,_,store,loc,wt,⟨B,r,_,out⟩,_,_,time⟩ := a.run
  rw [store] at time
  obtain ⟨y,w,f,m,u,e⟩ := read c mem hi a.site a.words
  obtain ⟨l,r₁,m₁,v₁,u₁⟩ := inserting (c.frame f) m kn a.site.vol hh a.bound a.words e prep
  obtain ⟨start,back⟩ := Segment.split p
  have pre := (w.seq r₁) start
  obtain ⟨z,C,n,g,post,wc,keep,ans,le⟩ := resumeAt back
    ((c.frame f).frame u₁.keep) m₁ ha wt loc hh (u₁.input u) v₁
    (Accumulator.of_resume r) (((f.trans u₁.keep) 51 (by decide)).trans globalK) lim out
  refine ⟨z,C,11+(2*Reinsert.insertTime d X v+18)+n,?_,post,wc,
    f.trans (u₁.keep.trans keep),ans,?_⟩
  · change Trace _ _ _ _ _ _ ⟨pc+(prefixScan.size+continuation.size),_⟩ _
    rw [← Nat.add_assoc]
    exact .seq (.code pre) g
  · have fee := Accumulator.charge_le a.site.valid (Reinsert.enlarged d X v)
      j (flag d X v j)
    unfold Reinsert.insertTime Restoration.deliverTime at *
    omega

end DFVS.Flat.Back
