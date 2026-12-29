import LinkPathQuery
import LinkGate

/-! # Boundary, pivot selection and conditional path update on one program -/
namespace DFVS.Flat.LinkPath
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open LinkGate (high low)
open Pivot (base)
open Induce (Mem)
variable {V : Type} [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ} {A D : Mask V}
  {q k j : ℕ} {y z : Data 48} {N : Mem}

def boundary := LinkGate.compute .boundary (low 0) (low 0) (high 0)

theorem boundary_good : boundary.Good := LinkGate.good _ _ _ _

theorem boundary_run (h : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (e : ExactBoundary.Done q key d y.mem N A) :
    ∃ z, boundary.RunsTo (width q) y z (LinkGate.cost d .boundary) ∧
      Loc z d q k j ∧ z.mem = N := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have big : 20*q ≤ base q := RegionStage.lower hq
  obtain ⟨go,ad,fr⟩ := LinkGate.setup h hq (low 0) (low 0) (high 0)
    (by simpa [low,high,LinkGate.Addr.atQ] using show q ≤ base q by omega)
    (by simpa [low,high,LinkGate.Addr.atQ] using show q ≤ base q by omega)
    (by simp [high,LinkGate.Addr.atQ]; omega)
  simp only [LinkGate.Addr.atQ,low,high,if_true,Bool.false_eq_true,if_false,
    Nat.zero_mul,Nat.add_zero] at ad
  have h' := h.frame (r := 0) (by decide) (fun i hi _ => fr i hi)
  obtain ⟨T,f,g⟩ := e.calls
  have fit := (Pivot.room hq).of_le (show base q + q ≤ _ by omega)
  obtain ⟨x,move,t,rfl,fr'⟩ := LinkGate.wipe h' ad hv hm big fit f
  have hx := h'.frame (r := 0) (by decide) (fun i hi _ => fr' i hi)
  obtain ⟨z,use,eq,fr''⟩ := LinkGate.operate hx t hq g
  have u := (go.seq move).seq use
  rw [show 10 + (9 + 2 * SccReset.cost d) + (15 + 2 * Gates.cost .boundary d) =
    LinkGate.cost d .boundary by unfold LinkGate.cost; omega] at u
  exact ⟨z,u,hx.frame (r := 0) (by decide) (fun i hi _ => fr'' i hi),eq⟩

def pickArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.const 2 2,.copy 3 28,.copy 4 31,.const 5 5,.bin .mul 5 5 27,
  .copy 6 34,.const 7 0,.const 8 0,.const 9 0,.copy 10 47,.const 11 0]

def pick := Link.call (Layout.low (by decide : 11+2 ≤ 48)) pickArgs CutPick.program 0 25

theorem pick_good : pick.Good := Link.call_good _ _ CutPick.fixed.2 _ _

omit [DecidableEq V] in
theorem pick_run (h : Loc y d q k (j%2)) (hq : 0 < q)
    (e : CutPick.Picked q y.mem N key d A D j) :
    ∃ z t, pick.RunsTo (width q) y z t ∧ t ≤ 15+2*CutPick.cost d ∧
      z.mem = N ∧ z.regs 25 = (CutPick.pivot d A D).isSome.toNat := by
  have hi := NetMasks.room hq
  have ok : Arg.Safe (width q) y pickArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,pickArgs,Function.update,h.volume]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := CutPick.entry y.mem q j d
  have reg (i : Fin 11) :
      (Arg.eval y pickArgs).regs ((Layout.low (by decide : 11+2 ≤ 48)).reg i) =
      x.data.regs i := by
    fin_cases i <;> first | rfl | simp [x,CutPick.entry,CutPick.regs,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,pickArgs,Function.update,h.volume,h.diag,h.arcpos,
      h.base,h.rounds]
  obtain ⟨m,t,go,mem,_,stop,l⟩ := e.trace
  obtain ⟨z,run,val,eq,_⟩ := Link.native (limit := 26) (by decide : 11+2 ≤ 48) (by decide)
    (by simp [pickArgs,Arg.dest]) CutPick.fixed.2.2 ok e.initial reg rfl rfl go stop 25
  refine ⟨z,_,run,?_,eq.trans mem,val⟩
  rw [Link.ticks,show pickArgs.length = 13 from rfl]; omega

def inspect := boundary.seq pick

theorem inspect_good : inspect.Good := boundary_good.seq pick_good

theorem inspect_run [Fintype V] (s : Loc y d q k (j%2)) (hv : d.vol ≤ q)
    (hm : Words (width q) y.mem) (m : CutPath.Inspected q y.mem N key d A D j) :
    ∃ z t, inspect.RunsTo (width q) y z t ∧ t ≤ 49+2*(CutPath.scan d A D).ram ∧
      z.mem = N ∧ z.regs 25 = (CutPath.selected d A D).isSome.toNat := by
  obtain ⟨P,e,f⟩ := m.trace
  obtain ⟨x,g,h,rfl⟩ := boundary_run s hv hm e
  obtain ⟨z,t,a,l,mem,eq⟩ := pick_run h (lt_of_lt_of_le (Nat.succ_pos _) hv) f
  refine ⟨z,_,g.seq a,?_,mem,eq⟩
  simp only [CutPath.scan,CutPath.boundaryCost,LinkGate.cost]
  omega

end DFVS.Flat.LinkPath
