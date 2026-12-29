import LinkInitial

/-! # Compression from the enlarged bank to the first answer -/
namespace DFVS.Flat.LinkCarry
open Cslib.WordRAM
open Link (Segment At)
open LinkTrial (Input Header Visits)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
    {q i j g pc b : ℕ} {M N A T : Mem} {y : Data 48} {key : V → ℕ} {W : Mask V}
    {Q : Program .standard 48} {worker : Segment 48}

def enumerate (worker : Segment 48) := initial.seq (visits worker)

theorem safe (h : worker.Good) : (enumerate worker).Good := initial_good.seq (good h)

theorem size (worker : Segment 48) : (enumerate worker).size = 505+worker.size := by
  change initial.size+(2*counter.length+1+(LinkTrial.trial worker).size+3) = _
  rw [initSize,fixed.1,LinkTrial.size]
  omega

theorem beginLoop (h : Input y d q i g j) (mem : y.mem = pair (width q) M A)
    (hv : d.vol ≤ q) (ha : Words (width q) A) (hg : WorkTransfer.Source q i M key d)
    (r : GuessInput.Ready q key d W g M T) :
    ∃ z, initial.RunsTo (width q+1) y z (2*Reinsert.listTime d W+34) ∧
      Live q i g j d key (SubsetLoop.entry T (4*q) (d.vs.filter W).length) z A 0 := by
  obtain ⟨a,k,_⟩ := LinkTrial.setup h hv
  obtain ⟨v,c,m,f,e⟩ := readList k ((Link.Arg.mem _ _).trans mem) hv r
  have src : WorkTransfer.Source q i T key d :=
    hg.frame fun z l => r.frame z (.inr (by omega))
  obtain ⟨z,p,live⟩ := registers f m hv e r.fits r.words ha src
  refine ⟨_,?_,live⟩
  rw [show 2*Reinsert.listTime d W+34 = 6+(2*Reinsert.listTime d W+17)+11 by omega]
  exact (a.seq c).seq p

/-- All visits of a compression share a single ticket entry at offset 430. -/
theorem execute {K : ℕ} (limit : (d.card W).val+j ≤ K) (f : At Q pc ((enumerate worker).code pc)) (h : Input y d q i g j)
    (mem : y.mem = pair (width q) M A) (hv : d.vol ≤ q) (ha : Words (width q) A)
    (hg : WorkTransfer.Source q i M key d) (hz : b ≠ 1)
    (c : Accumulator.Resume q key d W g j b M N) :
    ∃ z B n, Visits key q Q (site (pc+initial.size)) worker K ⟨pc,y⟩
      ⟨pc+(enumerate worker).size,z⟩ n ∧
      z.mem = pair (width q) N B ∧ Words (width q) B ∧ Header z d q i g j ∧
      z.regs 47 = Accumulator.flag (Reinsert.resume oracleFree d W j b).val ∧
      n ≤ Accumulator.charge d W j b := by
  rw [Accumulator.Resume,if_neg hz] at c
  obtain ⟨T,r,_,complete,eq⟩ := c
  obtain ⟨x,start,live⟩ := beginLoop h mem hv ha hg r
  obtain ⟨a,s⟩ := Segment.split f
  have lk := block s
  obtain ⟨_,_,_,n,tr,_,_⟩ := complete.trace
  obtain ⟨z,B,t,loop,st,le⟩ := iterate limit lk live tr
  obtain ⟨u,exit,mu,bit,k⟩ := finish lk st
  have fee := (tr.correct rfl).2.2.2.2
  rw [eq] at bit
  refine ⟨u,B,2*Reinsert.listTime d W+34+(t+4),?_,mu,st.words,k,bit,?_⟩
  · change Visits _ _ _ _ _ _ _ ⟨pc+(initial.size+(visits worker).size),_⟩ _
    rw [← Nat.add_assoc]
    exact .seq (.code (start a)) (.seq loop (.code exit))
  · rw [Accumulator.charge,Guesses.charge,if_neg hz,if_neg hz,SubsetLoop.cost]
    omega

end DFVS.Flat.LinkCarry
