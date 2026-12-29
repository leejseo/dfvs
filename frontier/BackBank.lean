import BackCursor

/-! # Calling a scan in the low bank of the restoration machine -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Relocate (Code)
open Slots (width)
open Induce (Mem)
open WorkMemory (pair)
variable {p q n v : ℕ} {x y : Data R} {s t : State p}
    {P : Code p} {args : List (Arg R)} {out : Fin R} {A : Mem}

def Unchanged (x y : Data R) := ∀ i : Fin R, 21 ≤ i.val → i.val ≠ 47 → y.regs i = x.regs i

theorem Unchanged.keep (u : Unchanged x y) : Keep x y :=
  fun i hi => u i (by omega) (by omega)

theorem Unchanged.input {V : Type} {d : Indexed.Data V} {i h j : ℕ}
    (u : Unchanged x y) (a : LinkTrial.Input (low (m:=16) x) d q i h j) :
    LinkTrial.Input (low (m:=16) y) d q i h j := by
  rcases a with ⟨a,b,c,d,e,f,g⟩
  constructor <;> simp only [low] at * <;>
    rw [u _ (by decide) (by decide)] <;> assumption

theorem bank (h : p+2 ≤ R) (hp : p+2 ≤ 21)
    (ho : out.val < 21 ∨ out = 47) (ha : ∀ a ∈ args, a.dest.val < 21)
    (no : ¬ P.ReadsWidth) (ok : Arg.Safe (width q+1) x args)
    (mem : x.mem = pair (width q) s.data.mem A) (hx : s.data.Bounded (width q))
    (reg : ∀ i, (Arg.eval x args).regs ((Layout.low h).reg i) = s.data.regs i)
    (base : (Arg.eval x args).regs (Layout.low h).base = 0)
    (go : Runs (width q) P s t n) (stop : step (width q) P t = .halt v) :
    ∃ z, (Link.call (Layout.low h) args P s.pc out).RunsTo (width q+1) x z
      (Link.ticks args (n+1)) ∧
      z.mem = pair (width q) t.data.mem A ∧ z.regs out = v ∧ Unchanged x z := by
  have rm : 0+2^width q ≤ 2^(width q+1) := by rw [pow_succ]; omega
  have view : Link.View (Layout.low h) (width q) 0 s.data (Arg.eval x args) :=
    ⟨reg,base,fun a f => by rw [Arg.mem,mem,Nat.zero_add,WorkMemory.low f]⟩
  obtain ⟨z,r,u⟩ := Link.invoke rm no ok hx view go stop out
  refine ⟨z,r,?_,u.reg,?_⟩
  · funext a
    by_cases f : Fits (width q) a
    · rw [WorkMemory.low f]
      simpa only [Nat.zero_add] using u.words a f
    rw [u.mem _ (.inr (by unfold Fits at f; omega)),mem]
    simp only [pair,if_neg (show ¬ a < 2^width q from f)]
  · intro i lo ne
    have et : (Layout.low h).temp.val = p+1 := rfl
    have hl : (47 : Fin R).val = 47 := rfl
    exact u.away i (by omega) (by omega) (fun j => by
      have e : ((Layout.low h).reg j).val = j.val := rfl
      omega) (fun a m => by have := ha a m; omega)

end DFVS.Flat.Back
