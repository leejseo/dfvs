import ResidentISAPool

/-! # Closed programs for the two requests on resident masks -/
namespace DFVS.Flat.ResidentISA
open Cslib.WordRAM
open Link (Segment Arg At)
open Slots (width Words stride BankAt)
open Indexed (Mask)
open Induce (Mem)

def block (trace : Bool) := (if trace then gate else cut).seq
    (Segment.assignments ([.const 106 1] : List (Arg 108)))

def program (trace : Bool) := (block trace).close 106

theorem good (trace : Bool) : (block trace).Good := by
  apply Segment.Good.seq
  · split
    · exact gate_good
    · exact cut_good
  exact Segment.assignments_good _

theorem fixed (trace : Bool) : Link.Fixed (program trace) := Segment.close_fixed (good trace) 106

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W C L T U : Mask V}
  {x y z : Data 108} {q w h b D p s j t : ℕ} {M N : Mem} {r : Bool}

structure Run (r : Bool) (w : ℕ) (y z : Data 108) (t : ℕ) : Prop where
  trace : (block r).RunsTo w y z t
  stop : step w (program r) ⟨0+(block r).size,z⟩ = .halt 1
  flag : z.regs 106 = 1
  frame : ResidentISA.Keep y z

theorem Run.runs (e : Run r w y z t) :
    Runs w (program r) ⟨0,y⟩ ⟨0+(block r).size,z⟩ t := by
  have h : At (program r) 0 ((block r).code 0 ++ [.halt 106]) := At.whole _
  exact e.trace h.left

theorem Run.halt (e : Run r w y z t) :
    Executes w (program r) ⟨0,y⟩ 1 (t+1) :=
  Executes.of_runs e.runs (Executes.halt e.stop)

theorem close (hw : Fits w 1) (g : (if r then gate else cut).RunsTo w y x t)
    (f : Keep y x) : ∃ z, Run r w y z (t+1) ∧ z.mem = x.mem := by
  let l : List (Arg 108) := [.const 106 1]
  let z := Arg.eval x l
  have ok : Arg.Safe w x l := ⟨hw,trivial⟩
  have code : At (program r) 0 ((block r).code 0 ++ [.halt 106]) := At.whole _
  have last := code.right.single
  rw [(block r).length] at last
  refine ⟨z,⟨g.seq (Segment.assign ok),step_halt (s := ⟨0+(block r).size,z⟩) last,rfl,
    f.trans ?_⟩,rfl⟩
  intro i hi
  exact Function.update_of_ne (show i ≠ 106 by unfold saved at hi; omega) 1 x.regs

variable [Fintype V] [DecidableEq V]

theorem traceChoice (a : Request y d q h b D s j) (k : MaskLoad.Setup q y.mem key d)
    (hh : h ≤ q) (hb : b ≤ q) (hw : width q ≤ w) (hy : y.Bounded w)
    (zero : y.regs 107 = 0) (hi : D+s ≤ h+b → GateMachine.bits q (D+s) j ≤ w)
    (ht : Slots.BankAt y.mem key T (23*q))
    (e : GateResident.Computed q y.mem N key d W C L T h b D s j) :
    ∃ z t, Run true w y z t ∧ z.mem = N ∧
      t+1 ≤ 2580*(d.traceChoice W C L T h b D s j).time := by
  obtain ⟨x,n,g,l,m,f⟩ := gate_run a k hh hb hw hy zero hi ht e
  have one := ((NetMasks.room k.hq).mono hw).of_le (show 1 ≤ _ by have := k.hq; omega)
  obtain ⟨z,r,u⟩ := close (r := true) one g f
  exact ⟨z,_,r,u.trans m,le_trans (Nat.add_le_add_right l 2) (gateBill_le k.hd W C L T h b D s j)⟩

theorem chooseCut (a : CutRequest y d q p j) (k : MaskLoad.Setup q y.mem key d)
    (hp : p ≤ q) (hw : width q ≤ w) (hy : y.Bounded w)
    (hW : BankAt y.mem key W (14*q)) (hC : BankAt y.mem key C (20*q))
    (hU : BankAt y.mem key U (21*q)) (hL : BankAt y.mem key L (22*q))
    (e : Pool.Computed q y.mem N key d W C L U p j) :
    ∃ z t, Run false w y z t ∧ z.mem = N ∧
      t+1 ≤ 2580*(d.chooseCut W C L U p j).time := by
  obtain ⟨x,n,g,l,m,f⟩ := cut_run a k hp hw hy hW hC hU hL e
  have one := ((NetMasks.room k.hq).mono hw).of_le (show 1 ≤ _ by have := k.hq; omega)
  obtain ⟨z,r,u⟩ := close (r := false) one g f
  exact ⟨z,_,r,u.trans m,l⟩

end DFVS.Flat.ResidentISA
