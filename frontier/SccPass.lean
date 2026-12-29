import SccSim

/-!
# Running all ticks of a depth-first pass

Start at PC zero and concatenate the actual counter, stack and memory
instructions. The final instruction returns the first output address.
-/
namespace DFVS.Flat.SccPass
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words WritesIn)
open SccStore (Space Table Tagged Live bank tags vector)
open SccStep (atPC program)

variable {V : Type} {key : V → ℕ} {A : V → List V} {L : List V} {M N : Mem}
  {w q b h r o n m t : ℕ}

def cost (n m : ℕ) := 22*(2*n+m)+2

def entry (q b h r o n m : ℕ) (L : List V) (M : Mem) : State 15 :=
  atPC 0 (bank b q h r o (2*n+m) (RamScc.start L) M) 0 0 0

variable [DecidableEq V]

def result (L : List V) (A : V → List V) (n m o : ℕ) :=
  o-2*(RamScc.pass L A n m).work.out.length

structure Done (w q b h r o n m : ℕ) (key : V → ℕ) (A : V → List V)
    (L : List V) (M N : Mem) : Prop where
  words : Words w N
  frame : WritesIn M N (b+6*q) o
  output : let U := (RamScc.pass L A n m).work.out
           Block.HoldsList (o-2*U.length) (vector key U) N
  marks : Tagged key b q N (RamScc.pass L A n m).work
  trace : ∃ x y z t, t+1 ≤ cost n m ∧
    Runs w program (entry q b h r o n m L M)
      (atPC 34 (bank b q h r o 0 (RamScc.pass L A n m) N) x y z) t ∧
    step w program (atPC 34 (bank b q h r o 0 (RamScc.pass L A n m) N) x y z) =
      .halt (result L A n m o)
  halt : ∃ t ≤ cost n m, run w program (cost n m) (entry q b h r o n m L M) =
    some (result L A n m o,t)

omit [DecidableEq V] in
theorem initial (hs : Space w q b h r o) (hv : n+m+1 ≤ q) (hm : Words w M)
    (L : List V) : (entry q b h r o n m L M).data.Bounded w := by
  have endSpace := hs.endSpace
  have sep := hs.sep
  have row := hs.hhi
  unfold tags at row
  apply SccStep.Bank.bounded hm
  all_goals
    apply hs.room.of_le
    try simp only [bank,RamScc.start,RamScc.blank,SccStore.top,SccStore.bottom,
      tags,List.length_nil]
    omega

variable [Fintype V]

/-- Run any number of remaining ticks from a live configuration.
The temporary registers on exit are the inputs of the next tick. -/
theorem clock {c : RamScc.Config V}
    (hs : Space w q b h r o) (hn : Keys.Names key q) (hf : Fits w t)
    (hq : n < q) (he : 2*n ≤ r) (hc : Fintype.card V = n)
    (hb : RamScc.Bounded n c) (ha : Live key A b q h r o c M)
    (x y z : ℕ) :
    ∃ N x' y' z' l, l ≤ 22*t ∧
      Runs w program (atPC 0 (bank b q h r o t c M) x y z)
        (atPC 0 (bank b q h r o 0 (RamScc.clock A t c) N) x' y' z') l ∧
      WritesIn M N (b+6*q) o ∧ Live key A b q h r o (RamScc.clock A t c) N := by
  induction t generalizing M c x y z with
  | zero => exact ⟨M,x,y,z,0,le_rfl,.refl _,fun _ _ => rfl,ha⟩
  | succ t ih =>
    obtain ⟨P,tick,frame,live⟩ := SccStore.simulate hs hn hf hq he hc hb ha
    obtain ⟨u,v,a,k,le,first⟩ := tick x y z
    obtain ⟨N,x',y',z',l,bound,rest,tail,endLive⟩ :=
      ih (hf.of_le (Nat.le_succ t)) (hb.step A) live u v a
    exact ⟨N,x',y',z',k+l,by omega,first.trans rest,frame.trans tail,endLive⟩

theorem execute (hs : Space w q b h r o) (hn : Keys.Names key q)
    (hv : n+m+1 ≤ q) (hc : Fintype.card V = n) (hm : Words w M)
    (ha : Table key A b q h M) (hl : L.length = n) (he : 2*n ≤ r)
    (hr : Block.HoldsList (r-2*n) (vector key L) M)
    (hz : ∀ v, M (b+6*q+key v) = 0) :
    ∃ N, Done w q b h r o n m key A L M N := by
  have hb : RamScc.Bounded n (RamScc.start L) := by
    refine ⟨by simp [RamScc.start,hl],?_,fun _ => Nat.zero_le _⟩
    simp [RamScc.start,RamScc.blank,RamScc.Work.seen]
  have live : Live key A b q h r o (RamScc.start L) M := by
    refine ⟨ha,?_,Block.holdsList_nil _ _,hz,True.intro,fun ne => (ne rfl).elim⟩
    simpa only [RamScc.start,hl] using hr
  have hf : Fits w (2*n+m) := hs.room.of_le (by have := hs.endSpace; omega)
  obtain ⟨N,x,y,z,l,le,go,frame,done⟩ :=
    clock hs hn hf (by omega) he hc hb live 0 0 0
  let B := bank b q h r o 0 (RamScc.pass L A n m) N
  have stop := SccStep.stop (w := w) (b := B) rfl x y z
  have tr : Runs w program (entry q b h r o n m L M) (atPC 34 B x y z) (l+1) :=
    go.trans (.single stop)
  have halt : step w program (atPC 34 B x y z) = .halt (result L A n m o) :=
    SccStep.done B x y z
  have bound : l+1+1 ≤ cost n m := by unfold cost; omega
  exact ⟨N,(tr.bounded (initial hs hv hm L)).2,frame,done.output,done.marks,
    ⟨x,y,z,l+1,bound,tr,halt⟩,⟨l+1+1,bound,run_mono
      (Executes.of_runs tr (Executes.halt halt)).run_eq bound⟩⟩

end DFVS.Flat.SccPass
