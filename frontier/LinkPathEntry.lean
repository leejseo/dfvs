import LinkDriver
import LinkPathInspect
import CutSide

/-!
# Register conventions for the two queries and the pivot scan

The path controller lives in the upper bank. Every call reconstructs
the worker parameters from the controller and a pair of root constants,
and returns just its result flag to register 61.
-/
namespace DFVS.Flat.LinkPath
open Cslib.WordRAM
open Link (Arg Layout Segment)
open LinkPorts (Match high crop)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open CutControl (Bank config)
open Induce (Mem)
open Pivot (base)
open NetBuild (wireBase)

def layout : Layout 12 66 := high 50 (by decide)
def low : Layout 48 66 := Layout.low (by decide)

def args : List (Arg 66) := [
  .copy 26 56, .copy 27 53, .const 28 8, .bin .mul 28 28 27,
  .bin .mul 29 52 54,.bin .add 31 28 29,.bin .mul 30 52 55,.bin .add 30 31 30,
  .copy 32 64,.copy 33 65,.const 34 43,.bin .mul 0 27 27,.bin .mul 34 34 0,
  .const 35 4,.bin .mul 35 35 27,.bin .add 35 34 35,.copy 47 60,.const 48 0]

def load (y : Data 66) := crop (by decide : 48+2 ≤ 66) (Arg.eval y args)

def worker (A : Segment 48) := LinkPorts.exec (by decide : 48+2 ≤ 66) args A 25 61

theorem worker_good {A : Segment 48} (h : A.Good) : (worker A).Good :=
  LinkPorts.exec_good _ _ h _ _

variable {V : Type} {d : Indexed.Data V} {y z : Data 66} {q p w t : ℕ} {v : Data 48}
  {b : Bank} {a : CutControl.Config} {g : Bool} {A : Segment 48} {N : Mem}

structure Ready (y : Data 66) (a : CutControl.Config) (b : Bank) : Prop where
  state : Match layout (b.data a) y
  exponent : y.regs 64 = width a.q
  ctrl : y.regs 65 = 2*2^width a.q

theorem Ready.mem (s : Ready y a b) : (load y).mem = b.mem := by
  change (Arg.eval y args).mem = b.mem
  rw [Arg.mem]; exact s.state.mem

set_option maxHeartbeats 950000 in
theorem Ready.init (s : Ready y (config d q p g) b) (hv : d.vol ≤ q)
    (hw : width q ≤ w) : Arg.Safe w y args ∧ Loc (load y) d q p b.bit := by
  have r₂ : y.regs 52 = 2 := s.state.regs 2
  have r₃ : y.regs 53 = q := s.state.regs 3
  have r₄ : y.regs 54 = d.vs.length := s.state.regs 4
  have r₅ : y.regs 55 = d.es.length := s.state.regs 5
  have r₆ : y.regs 56 = p := s.state.regs 6
  have r₁₀ : y.regs 60 = b.bit := s.state.regs 10
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := (NetMasks.room hq).mono hw
  unfold Indexed.Data.vol at hv
  constructor
  · simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,args,Function.update,r₂,r₃,r₄,r₅]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  constructor
  all_goals first | exact r₆ | exact r₃ | exact r₁₀ | exact s.exponent | exact s.ctrl |
    simp [load,crop,Layout.low,Arg.eval,Arg.value,Arg.assign,Arg.dest,args,Function.update,
      r₂,r₃,r₄,r₅,base,wireBase]

private theorem same (a : CutControl.Config) (b : Bank) (N : Mem) (v : ℕ)
    (i : Fin 12) (e : i ≠ 11) :
    (b.data a).regs i = (({b with mem := N, ok := v} : Bank).data a).regs i := by
  fin_cases i <;> simp [Bank.data] at e ⊢

theorem Ready.after (s : Ready y a b) (m : z.mem = N) (v : ℕ) (r : z.regs 61 = v)
    (fr : ∀ i : Fin 66, 50 ≤ i.val → i ≠ 61 → z.regs i = y.regs i) :
    Ready z a {b with mem := N, ok := v} := by
  refine ⟨⟨?_,(fr 62 (by decide) (by decide)).trans s.state.base,m⟩,
    (fr 64 (by decide) (by decide)).trans s.exponent,(fr 65 (by decide) (by decide)).trans s.ctrl⟩
  intro i
  by_cases e : i = 11
  · subst i; exact r
  have l : (layout.reg i).val = 50+i.val := rfl
  have : layout.reg i ≠ 61 := by omega
  rw [fr _ (by omega) this,s.state.regs]
  exact same a b N v i e

theorem work (s : Ready y a b) (hw : width a.q ≤ w) (hy : y.Bounded w)
    (ok : Arg.Safe w y args) (ha : A.Good)
    (r : A.RunsTo (width a.q) (load y) v t) :
    ∃ z, (worker A).RunsTo w y z (args.length+2*(t+1)+2) ∧
      Ready z a {b with mem := v.mem, ok := v.regs 25} := by
  obtain ⟨z,run,reg,mem,fr⟩ := LinkPorts.enter (off := 50)
    (by decide : 48+2 ≤ 66) (by decide) (by simp [args,Arg.dest])
    ha ok hy rfl hw r 25 61
  exact ⟨z,run,s.after mem _ reg fr⟩

end DFVS.Flat.LinkPath
