import PivotScan
import SplitStart

/-!
# Decoding the result of the pivot scan

The single return word is placed in register 9 of the suspended split.
The program computes both reply registers and preserves the rest of
the split bank, including the entire memory and all scratch words.
-/

namespace DFVS.Flat.PivotReply
open Cslib.WordRAM
open Induce (Mem)
open SplitStart (Bank reply)
open PivotScan (encode)

variable {V : Type} {w q b k n : ℕ} {M : Mem} {z : Bank} {d : Indexed.Data V} {key : V → ℕ}

def program : Program .standard 13 := [
  .op (.copy 8 0),
  .branch (.eq 9 0) 4,
  .op (.bin .sub 9 9 1),
  .op (.copy 8 1),
  .halt 8]

theorem fixed : program.length = 5 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def entry (z : Bank) (n : ℕ) : Data 13 := z.data.set 9 n

def cost (o : Option V) := if o.isSome then 5 else 3

theorem cost_le (o : Option V) : cost o ≤ 8 := by cases o <;> simp [cost]

theorem entry_bounded (hz : z.data.Bounded w) (hn : Fits w n) :
    (entry z n).Bounded w := hz.set hn

theorem encode_fits (o : Option V) (hn : Keys.Names key q) (hq : Fits w q) :
    Fits w (encode key o) := by
  cases o with
  | none => exact fits_zero w
  | some v => exact hq.of_le (hn.lt v)

private theorem reset (z : Bank) (n : ℕ) :
    Next w program ⟨0,entry z n⟩ ⟨1,({z with flag := 0, pivot := n} : Bank).data⟩ := by
  refine step_op (s := ⟨0,entry z n⟩) (o := .copy 8 0) rfl ?_
  rw [Op.eval_copy]
  apply congrArg some
  apply Data.ext
  · funext i; fin_cases i <;> rfl
  · rfl

theorem execute (z : Bank) (key : V → ℕ) (o : Option V) (hf : Fits w (encode key o)) :
    Runs w program ⟨0,entry z (encode key o)⟩ ⟨4,(reply z key o).data⟩ (cost o-1) := by
  cases o with
  | none =>
    refine Relation.RelatesInSteps.head _ _ _ _ (reset _ _) (.single ?_)
    unfold Next
    rw [step_branch (c := .eq 9 0) (t := 4) (by rfl),if_pos (by rfl)]
    rfl
  | some v =>
    let t : Bank := {z with flag := 0, pivot := key v+1}
    let u : Bank := {z with flag := 0, pivot := key v}
    have test : Next w program ⟨1,t.data⟩ ⟨2,t.data⟩ := by
      unfold Next
      rw [step_branch (c := .eq 9 0) (t := 4) (by rfl),
          if_neg (show ¬(Cond.eq 9 0).Holds t.data from Nat.succ_ne_zero _)]
    have dec : Next w program ⟨2,t.data⟩ ⟨3,u.data⟩ := by
      refine step_op (s := ⟨2,t.data⟩) (o := .bin .sub 9 9 1) rfl ?_
      change t.data.put w 9 (key v+1-1) = some u.data
      rw [Nat.add_sub_cancel,Data.put_of_fits (hf.of_le (Nat.le_succ _))]
      apply congrArg some
      apply Data.ext
      · funext i; fin_cases i <;> rfl
      · rfl
    have set : Next w program ⟨3,u.data⟩ ⟨4,(reply z key (some v)).data⟩ := by
      refine step_op (s := ⟨3,u.data⟩) (o := .copy 8 1) rfl ?_
      rw [Op.eval_copy]
      apply congrArg some
      apply Data.ext
      · funext i; fin_cases i <;> rfl
      · rfl
    exact .head _ _ _ _ (reset _ _) (.head _ _ _ _ test (.head _ _ _ _ dec (.single set)))

theorem finish (z : Bank) (key : V → ℕ) (o : Option V) :
    step w program ⟨4,(reply z key o).data⟩ = .halt o.isSome.toNat :=
  step_halt (s := ⟨4,(reply z key o).data⟩) (i := 8) rfl

theorem halt (z : Bank) (key : V → ℕ) (o : Option V) (hf : Fits w (encode key o)) :
    run w program (cost o) ⟨0,entry z (encode key o)⟩ =
      some (o.isSome.toNat,cost o) := by
  have h := (Executes.of_runs (execute z key o hf) (Executes.halt (finish _ _ _))).run_eq
  rwa [Nat.sub_add_cancel (show 1 ≤ cost o by cases o <;> simp [cost])] at h

theorem bounded {s : State 13} {t : ℕ} (hz : z.data.Bounded w) (hn : Fits w n)
    (go : Runs w program ⟨0,entry z n⟩ s t) : s.data.Bounded w :=
  go.bounded (entry_bounded hz hn)


/-- In particular the entire reply is available for the entry bank
of any graph. No identification of a vertex from its key is needed. -/
theorem at_entry (M : Mem) (d : Indexed.Data V) (q k : ℕ) (key : V → ℕ) (o : Option V)
    (hf : Fits w (encode key o)) :
    Runs w program ⟨0,entry (SplitStart.entry M d q k) (encode key o)⟩
      ⟨4,(reply (SplitStart.entry M d q k) key o).data⟩ (cost o-1) :=
  execute _ _ _ hf

private theorem halt_fits {s : State 8} (hs : s.data.Bounded w)
    (h : step w PivotScan.program s = .halt n) : Fits w n := by
  unfold step at h
  split at h <;> first | contradiction | (split at h <;> contradiction) | (cases h; apply hs.1)

variable [Fintype V] [DecidableEq V]

/-- The return word actually supplied by the arc scan fits. -/
theorem scanned_fits (hs : PivotScan.Scanned w M key d q b) :
    Fits w (encode key (d.pivot Indexed.zero).val) := by
  obtain ⟨y,_,go,_,endp,_⟩ := hs.trace
  exact halt_fits (go.bounded hs.start) endp

/-- The two runs share their memory and carry the very same result word
from the scan's halt into register 9. The split bank may already contain
the cursor at the end of its initial clear pass. -/
theorem handoff (hs : PivotScan.Scanned w M key d q b)
    (hz : z.data.Bounded w) (hm : z.mem = M) :
    let o := (d.pivot Indexed.zero).val
    ∃ y t n,
      Runs w PivotScan.program ⟨0,PivotScan.entry M d q b⟩ y t ∧
      step w PivotScan.program y = .halt n ∧ t+1 = PivotScan.cost d ∧
      (entry z n).mem = y.data.mem ∧ (entry z n).Bounded w ∧
      Runs w program ⟨0,entry z n⟩ ⟨4,(reply z key o).data⟩ (cost o-1) ∧
      step w program ⟨4,(reply z key o).data⟩ = .halt o.isSome.toNat ∧
      (reply z key o).data.mem = M ∧ (reply z key o).data.Bounded w ∧
      t+1+cost o ≤ PivotScan.cost d+8 := by
  obtain ⟨y,t,go,frame,endp,len⟩ := hs.trace
  have hf := scanned_fits hs
  have hr := execute z key _ hf
  have hb := entry_bounded hz hf
  refine ⟨y,t,_,go,endp,len,hm.trans frame.symm,hb,hr,finish _ _ _,hm,hr.bounded hb,?_⟩
  rw [len]
  exact Nat.add_le_add_left (cost_le _) _

end DFVS.Flat.PivotReply
