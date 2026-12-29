import LinkAdvance

/-! # Correctness and cost of the fixed separator loop

The amortized bound includes 100 times the cost of the query whose
answer is already in memory. This pays for each subsequent query at
the preceding backward jump, including the last unsuccessful one.
-/
namespace DFVS.Flat.LinkAdvance
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (BankAt width Keep)
open Pivot (base)
open Indexed (Mask zero Division single Code)
open LinkIf (branch)
open LinkExit (Result)

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
  {key : V → ℕ} {B S R Y : Mask V} {v : V}
  {q k j t : ℕ} {x y z : Data 48} {p : Division V}

theorem lower (hd : d.Valid) (v : V) (B : Mask V) (k : ℕ) :
    6*d.vs.length+7 ≤ (d.rootPair v B k).time := by
  rw [RootQuery.time_eq hd,RootQuery.amount]
  omega

theorem missing (h : Current y d key q k j v S B)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (e : (d.rootPair v B k).val = none) :
    ∃ z u, advance.RunsTo (width q) y z u ∧ u ≤ 66*d.vs.length+80 ∧
      Result y z d key q k (Indexed.Data.smaller k S B) := by
  have flag := h.flag
  rw [e] at flag
  obtain ⟨z,_,go,le,r⟩ := LinkExit.failure (LinkExit.set0 h.out 0) hd hn hv hk h.block h.sep
  have run := LinkIf.yes (by decide : (25 : Fin 48) ≠ 0) (fits_zero _)
    (show y.regs 25 = 0 from flag) (LinkDivision.evaluate.seq handle) go
  exact ⟨z,_,run,by omega,r.before (fun _ _ _ => rfl) (fun _ _ => rfl)⟩

theorem entered (h : Current y d key q k j v S B)
    (e : (d.rootPair v B k).val = some (R,Y))
    {m n : ℕ} (g : LinkDivision.evaluate.RunsTo (width q) (y.set 0 0) x m)
    (r : handle.RunsTo (width q) x z n) :
    advance.RunsTo (width q) y z (2+(m+n)+1) := by
  have yes : y.regs 25 ≠ 0 := by rw [h.flag,e]; exact Nat.one_ne_zero
  exact LinkIf.no (by decide : (25 : Fin 48) ≠ 0) (fits_zero _) yes LinkExit.failed (g.seq r)

theorem chosen (h : LinkDivision.Computed x y d key q k j S B R Y)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (e : (d.regions k S B R Y).val.1 = some p) :
    ∃ z u, handle.RunsTo (width q) y z u ∧ u ≤ 78*d.vs.length+111 ∧
      Result y z d key q k p := by
  have flag : y.regs 25 ≠ 0 := fun g => by rw [(LinkExit.side h).1.mpr g] at e; contradiction
  obtain ⟨z,_,go,le,r⟩ := LinkExit.selected h hd hn hv e
  have run := LinkIf.no (by decide : (25 : Fin 48) ≠ 0) (fits_zero _) flag reduce go
  exact ⟨z,_,run,by omega,r⟩

set_option maxHeartbeats 1400000 in
theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (ht : t ≤ k) (h : Current y d key q k (t+1) v S B) :
    ∃ z u, loop.RunsTo (width q) y z u ∧
      u+100*(d.rootPair v B k).time ≤ 200*(d.rounds v k (t+1) S B).time ∧
      Result y z d key q k (d.rounds v k (t+1) S B).val := by
  induction t using Nat.strong_induction_on generalizing y S B with
  | h t ih =>
    have cost := lower hd v B k
    rw [Indexed.Data.rounds,Code.val_bind,Code.time_bind]
    cases e : (d.rootPair v B k).val with
    | none =>
      obtain ⟨_,_,go,le,out⟩ := missing h hd hn hv hk e
      refine ⟨_,_,LinkIf.stop go out.done,?_,out.set0 0⟩
      simp only [Code.time_pure]
      omega
    | some pair =>
      obtain ⟨R,Y⟩ := pair
      obtain ⟨a,b⟩ := h.pair R Y e
      obtain ⟨x,r,go,le,c⟩ := LinkDivision.execute (LinkExit.set0 h.out 0)
        hd hn hv hk a b h.block h.sep
      simp only [Code.val_bind,Code.time_bind]
      cases f : (d.regions k S B R Y).val.1 with
      | some p =>
        obtain ⟨_,_,run,u,out⟩ := chosen c hd hn hv f
        have ready := out.before (x := y) c.keep (fun i h => c.high i (by omega))
        refine ⟨_,_,LinkIf.stop (entered h e go run) out.done,?_,ready.set0 0⟩
        simp only [Code.time_pure]
        omega
      | none =>
        have flag := (LinkExit.side c).1.mp f
        obtain ⟨hs,hb⟩ := (LinkExit.side c).2
        have sep := c.sep
        have block := c.middle
        rw [← hs] at sep
        rw [← hb] at block
        simp only [Code.val_step,Code.time_step]
        cases t with
        | zero =>
          obtain ⟨z,_,run,u,out⟩ := last c.out hd hn hv hk sep block
          have handleRun := LinkIf.yes (by decide : (25 : Fin 48) ≠ 0) (fits_zero _)
            flag LinkExit.select run
          have ready := out.before (x := y) c.keep (fun i h => c.high i (by omega))
          rw [Indexed.Data.rounds,Code.val_pure,Code.time_pure]
          exact ⟨_,_,LinkIf.stop (entered h e go handleRun) out.done,by omega,ready.set0 0⟩
        | succ t =>
          have pivot : BankAt x.mem key (single v) (3*q) :=
            h.pivot.frame hn.lt (fun i _ u => c.low i (by omega))
          obtain ⟨z,_,run,u,next⟩ := more c.out hd hn hv hk ht (Nat.succ_pos _) sep block pivot
          have handleRun := LinkIf.yes (by decide : (25 : Fin 48) ≠ 0) (fits_zero _)
            flag LinkExit.select run
          obtain ⟨z',_,tail,l,out⟩ := ih t (by omega) (by omega) next.state
          have ready := out.before (x := x) next.keep next.high
          exact ⟨z',_,LinkIf.again (entered h e go handleRun) next.again tail,by omega,
            ready.before c.keep (fun i h => c.high i (by omega))⟩

end DFVS.Flat.LinkAdvance
