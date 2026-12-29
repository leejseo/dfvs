import LinkSend

/-! # Storing an immediate answer or merging a ticket reply -/
namespace DFVS.Flat.LinkTrial
open Cslib.WordRAM
open Link (Arg Segment Layout)
open Slots (width)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask)
variable {V : Type} {d : Indexed.Data V} {q i j g w b : ℕ} {M N A : Mem}
    {y z : Data 48} {key : V → ℕ} {I Y : Mask V}

def mergeArgs (r : Fin 48) : List (Arg 48) := [
  .copy 3 r,.const 0 2,.copy 1 29,.copy 2 30,.copy 4 28,
  .const 5 0,.const 6 0,.const 7 0,.const 8 1,.const 9 0]

def mergeLayout := Layout.low (by decide : 9+2 ≤ 48)
def merge (r : Fin 48) := Link.call mergeLayout (mergeArgs r) GuessUnion.program 0 31

theorem merge_good (r : Fin 48) : (merge r).Good := Link.call_good _ _ GuessUnion.fixed.2 _ _

theorem runMerge (r : Fin 48) (h : Header y d q i g j) (hb : y.regs r = b)
    (mem : ∀ a, Fits w a → y.mem a = M a) (hw : w ≤ width q+1)
    (t : GuessUnion.Written w q b (5*q) M N key d I Y) :
    ∃ z, (merge r).RunsTo (width q+1) y z (2*GuessUnion.cost d+12) ∧ z.regs 31 = 1 ∧
      Keeps y z ∧ (∀ a, Fits w a → z.mem a = N a) ∧ (∀ a, ¬Fits w a → z.mem a = y.mem a) := by
  have hx := t.initial
  have f : Fits (width q+1) 2 := (show Fits w 2 from hx.1 0).mono hw
  have ok : Arg.Safe (width q+1) y (mergeArgs r) := by
    simp [Arg.Safe,Arg.safe,mergeArgs,Arg.value,fits_zero,fits_one,f]
  have init : Link.View mergeLayout w 0 (GuessUnion.entry M d q b (5*q)).data
      (Arg.eval y (mergeArgs r)) := by
    refine ⟨?_,rfl,?_⟩
    · intro j
      fin_cases j <;> simp [mergeLayout,Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,
        mergeArgs,Function.update,GuessUnion.entry,GuessUnion.Bank.data,h.diag,h.stop,h.result,hb]
    · intro a ha
      rw [Nat.zero_add,Arg.mem,mem a ha]; rfl
  obtain ⟨a,go,e⟩ := t.trace
  have stop : step w GuessUnion.program ⟨10,a.data⟩ = .halt 1 :=
    step_halt (i:=8) (s:=⟨10,a.data⟩) rfl
  have room : 0+2^w ≤ 2^(width q+1) := by rw [Nat.zero_add]; exact Nat.pow_le_pow_right (by decide) hw
  obtain ⟨z,s,u⟩ := Link.invoke room GuessUnion.fixed.2.2 ok hx init go stop 31
  refine ⟨z,?_,u.reg,frame u (by decide) (by decide) (by decide) ?_,?_,?_⟩
  · change (merge r).RunsTo _ _ _ (Link.ticks (mergeArgs r) _) at s
    rw [Link.ticks,show (mergeArgs r).length = 10 by rfl] at s
    unfold GuessUnion.cost; convert s using 1; omega
  · simp [mergeArgs,Arg.dest,saved]
  · intro n hn
    rw [← e]
    have hn' := u.words n hn; rw [Nat.zero_add] at hn'; exact hn'
  · intro n hn
    exact u.mem n (.inr (by unfold Fits at hn; omega))
end DFVS.Flat.LinkTrial
