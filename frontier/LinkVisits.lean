import LinkCarry

/-! # Joining trial executions at a fixed ticket address -/
namespace DFVS.Flat.LinkTrial
open Cslib.WordRAM
open Link (At Segment)
open Slots (width Words)
open WorkMemory (pair)
open Indexed (Mask)
open Induce (Mem)

variable {V : Type} [DecidableEq V] [Fintype V] {q pc w : ℕ} {key : V → ℕ}
  {Q : Program .standard 48} {worker : Segment 48}

def reply (q : ℕ) (T C : Mem) (x : Option (Mask V)) (v : Data 48) : Data 48 :=
  ⟨(v.set 31 (bit x)).regs,pair (width q) T C⟩

/-- A run of the program with the ticket execution at its designated entry.
Its certificate includes the complete visit schedule and data memory. -/
inductive Visits (key : V → ℕ) (q : ℕ) (Q : Program .standard 48) (pc : ℕ)
    (worker : Segment 48) (K : ℕ) : State 48 → State 48 → ℕ → Prop where
  | code {s t n} (go : Runs (width q+1) Q s t n) : Visits key q Q pc worker K s t n
  | call {H : Indexed.Data V} {R : Mask V} {b : ℕ} {T B C : Mem} {v : Data 48}
      (site : At Q (target pc) (worker.code (target pc)))
      (tr : Service q key H R b T B C v) (limit : (H.card R).val+b ≤ K) :
      Visits key q Q pc worker K ⟨target pc,v⟩ ⟨target pc+worker.size,reply q T C (H.disjoint R b).val v⟩ (TicketMachine.charge H R b)
  | seq {s u t n m} (a : Visits key q Q pc worker K s u n)
      (b : Visits key q Q pc worker K u t m) : Visits key q Q pc worker K s t (n+m)

theorem Service.out {H : Indexed.Data V} {R : Mask V} {b : ℕ} {T B C : Mem} {v : Data 48}
    (s : Service q key H R b T B C v) :
    let x := (H.disjoint R b).val
    Responds q T C x v (reply q T C x v) := by
  refine ⟨rfl,?_,s.args.address,s.args.zero,?_⟩
  · simp [reply]
  · intro r hr
    have ne : r ≠ 31 := fun e => (by decide : ¬saved 31) (e ▸ hr)
    simp [reply,ne]

theorem Stage.run {K : ℕ} {d : Indexed.Data V} {W I : Mask V} {j : ℕ} {y : Data 48} {N A : Mem}
    (s : Stage q key d W I j y N A) (site : At Q pc ((trial worker).code pc))
    (ha : Words (width q) A) (limit : (d.card W).val+j ≤ K) :
    ∃ z C n, Visits key q Q pc worker K ⟨pc,y⟩ ⟨pc+(trial worker).size,z⟩ n ∧
      Words (width q) C ∧ Done q N C (answer d W I j) y z ∧ n ≤ GuessWork.charge d W j I := by
  rw [measured]
  rcases s with ⟨z,t,le,e,code⟩|⟨ok,proper,T,B,C,v,t,service,steps⟩
  · exact ⟨z,A,t,.code (code worker site),ha,e,le.trans (Nat.le_add_right ..)⟩
  · obtain ⟨enter,atWorker,leave⟩ := steps site
    obtain ⟨z,r,exit,last,le⟩ := leave _ service.out
    have size : ((d.isolate I).val.card (Indexed.diff W I)).val+(j-(d.card I).val) ≤ K := by
      rw [Indexed.Data.val_card] at limit ⊢
      have small : (d.vs.filter (Indexed.diff W I)).length ≤ (d.vs.filter W).length :=
        by simpa only [List.filter_filter,Indexed.diff,Bool.and_comm] using!
          List.length_filter_le (fun u => !I u) (d.vs.filter W)
      rw [Indexed.Data.val_isolate]
      exact (Nat.add_le_add small (Nat.sub_le _ _)).trans limit
    refine ⟨z,C,_,.seq (.code enter) (.seq (.call atWorker service size) (.code exit)),
      service.work.ready.words,last,?_⟩
    rw [if_neg (not_or.mpr ⟨ok,proper⟩)]
    omega

end DFVS.Flat.LinkTrial
