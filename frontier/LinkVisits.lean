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

/-- A run of the program with the ticket execution at its designated entry.
Its certificate includes the complete visit schedule and data memory. -/
inductive Visits (key : V → ℕ) (q : ℕ) (Q : Program .standard 48) (pc : ℕ)
    (worker : Segment 48) : State 48 → State 48 → ℕ → Prop where
  | code {s t n} (go : Runs (width q+1) Q s t n) : Visits key q Q pc worker s t n
  | call {H : Indexed.Data V} {R : Mask V} {b : ℕ} {T B C : Mem} {v l : Data 48}
      (site : At Q (target pc) (worker.code (target pc)))
      (tr : Service q key H R b T B C v)
      (ans : Responds q T C (H.disjoint R b).val v l) :
      Visits key q Q pc worker ⟨target pc,v⟩ ⟨target pc+worker.size,l⟩ (TicketMachine.charge H R b)
  | seq {s u t n m} (a : Visits key q Q pc worker s u n)
      (b : Visits key q Q pc worker u t m) : Visits key q Q pc worker s t (n+m)

def reply (q : ℕ) (T C : Mem) (x : Option (Mask V)) (v : Data 48) : Data 48 :=
  ⟨(v.set 31 (bit x)).regs,pair (width q) T C⟩

theorem Service.out {H : Indexed.Data V} {R : Mask V} {b : ℕ} {T B C : Mem} {v : Data 48}
    (s : Service q key H R b T B C v) :
    let x := (H.disjoint R b).val
    Responds q T C x v (reply q T C x v) := by
  refine ⟨rfl,?_,s.args.address,s.args.zero,?_⟩
  · simp [reply]
  · intro r hr
    have ne : r ≠ 31 := fun e => (by decide : ¬saved 31) (e ▸ hr)
    simp [reply,ne]

theorem Stage.run {d : Indexed.Data V} {W I : Mask V} {j : ℕ} {y : Data 48} {N A : Mem}
    (s : Stage q key d W I j y N A) (site : At Q pc ((trial worker).code pc))
    (ha : Words (width q) A) :
    ∃ z C n, Visits key q Q pc worker ⟨pc,y⟩ ⟨pc+(trial worker).size,z⟩ n ∧
      Words (width q) C ∧ Done q N C (answer d W I j) y z ∧ n ≤ GuessWork.charge d W j I := by
  rw [measured]
  rcases s with ⟨z,t,le,e,code⟩|⟨ok,proper,T,B,C,v,t,service,steps⟩
  · exact ⟨z,A,t,.code (code worker site),ha,e,le.trans (Nat.le_add_right ..)⟩
  · obtain ⟨enter,atWorker,leave⟩ := steps site
    obtain ⟨z,r,exit,last,le⟩ := leave _ service.out
    refine ⟨z,C,_,.seq (.code enter) (.seq (.call atWorker service service.out) (.code exit)),
      service.work.ready.words,last,?_⟩
    rw [if_neg (not_or.mpr ⟨ok,proper⟩)]
    omega

end DFVS.Flat.LinkTrial
