import LinkPause

/-! # The two banks and the ticket call inside one trial -/
namespace DFVS.Flat.LinkTrial
open Cslib.WordRAM
open Link (Segment At)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask diff)
open GuessGuard (status)
variable {V : Type} [DecidableEq V] [Fintype V] {d : Indexed.Data V}
    {q i g j : ℕ} {key : V → ℕ} {W I : Mask V} {M N A T : Mem} {y : Data 48}

structure Service (q : ℕ) (key : V → ℕ) (H : Indexed.Data V) (R : Mask V)
    (b : ℕ) (T B C : Mem) (v : Data 48) : Prop where
  mem : v.mem = pair (width q) T B
  args : Request v H q (H.card R).val b
  work : TicketSearch.Computed q key H R b B C
  digits : GuessWork.Counters q B C key H R b

def allowance (d : Indexed.Data V) (W I : Mask V) (j : ℕ) :=
  if status d W j I = 0 then 2*GuessGuard.ram d + 19
  else if status d W j I = 1 then 2*(GuessGuard.ram d + GuessUnion.cost d) + 33
  else ticks d I

def Stage (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W I : Mask V)
    (j : ℕ) (y : Data 48) (N A : Mem) : Prop :=
  let w := width q+1
  let x := answer d W I j
  let H := (d.isolate I).val
  let R := diff W I
  let b := j-(d.card I).val
  (∃ z t, t ≤ allowance d W I j ∧ Done q N A x y z ∧
     ∀ worker, (trial worker).RunsTo w y z t) ∨
  status d W j I ≠ 0 ∧ status d W j I ≠ 1 ∧ ∃ T B C v t, Service q key H R b T B C v ∧
    ∀ {worker : Segment 48} {pc : ℕ} {Q : Program .standard 48},
      At Q pc ((trial worker).code pc) →
      Runs w Q ⟨pc,y⟩ ⟨target pc,v⟩ t ∧
      At Q (target pc) (worker.code (target pc)) ∧
      ∀ l, Responds q T C (H.disjoint R b).val v l →
        ∃ z r, Runs w Q ⟨target pc+worker.size,l⟩ ⟨pc+(trial worker).size,z⟩ r ∧
          Done q N C x y z ∧ t+r ≤ allowance d W I j

set_option maxHeartbeats 1000000 in
theorem stage (hd : d.Valid) (h : Header y d q i g j) (mem : y.mem = pair (width q) M A)
    (hm : Words (width q) M) (ha : Words (width q) A) (hv : d.vol ≤ q)
    (hi : Fits (width q) (i+2*d.es.length)) (hg : g+q ≤ 3*q) (hj : j ≤ q)
    (t : GuessGuard.Prepared q M T key d W g j I)
    (ret : GuessWork.Return q i T N key d W j I) :
    Stage q key d W I j y N A := by
  obtain ⟨u,n,run,le,e,s,f⟩ := runCheck h mem hm hv hg hj t
  unfold Stage
  dsimp only
  have eq := simple hd W I j
  unfold GuessWork.Return at ret
  split at ret
  next no =>
    simp only [if_pos no] at eq
    subst N
    left
    refine ⟨u,n+(1+0),?_,⟨e,(s.result.trans no).trans eq.symm,f⟩,reject run s no⟩
    simp only [allowance,if_pos no]; omega
  next ok =>
    split at ret
    next yes =>
      simp only [if_neg ok,if_pos yes] at eq
      obtain ⟨z,r,m,b,l⟩ := immediate (h.frame f) e s ret
      left
      refine ⟨z,_,?_,⟨m,b.trans eq.symm,f.trans l⟩,direct run s yes r⟩
      simp only [allowance,if_neg ok,if_pos yes]; omega
    next proper =>
      simp only [if_neg ok,if_neg proper] at eq
      rw [t.stored_eq] at ret
      obtain ⟨B,C,out,sub,digits,merge⟩ := ret A ha
      obtain ⟨v,send,m,req,l⟩ := depart (h.frame f) e t.fits ha hv hi hj s out
      right
      refine ⟨ok,proper,T,B,C,v,n+1+1+(2*LinkTransfer.time d I+24+7),⟨m,req,sub,digits⟩,?_⟩
      intro worker pc Q code
      obtain ⟨initial,atCall,post⟩ := pause code run s ok proper send
      refine ⟨initial,atCall,?_⟩
      intro a ans
      have keep := (f.trans l).trans ans.frame
      obtain ⟨z,o,r,delta,last,bit,final⟩ := arrive (h.frame keep) ans.mem _ ans.bit
        ans.base ans.zero merge
      refine ⟨z,_,post r,⟨last,bit.trans eq.symm,keep.trans final⟩,?_⟩
      simp only [allowance,if_neg ok,if_neg proper,ticks]; omega

end DFVS.Flat.LinkTrial
