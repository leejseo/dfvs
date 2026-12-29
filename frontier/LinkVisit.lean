import LinkReset

/-! # One iteration of the linked intersection search -/
namespace DFVS.Flat.LinkCarry
open Cslib.WordRAM
open Link (Segment loc)
open LinkTrial (trial Visits)
open Slots (width Words)
open Induce (Mem)
open SubsetLoop (atPC)
open Indexed (Mask)
variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
    {q i pc g j n h u b e a c r k t : ℕ} {Q : Program .standard 48} {worker : Segment 48}
    {key : V → ℕ} {A B M N : Mem} {x y z : Data 48} {I W : Mask V}
    {X Y : Option (Mask V)}

theorem visit {K : ℕ} (limit : (d.card W).val+j ≤ K) (f : Block Q pc worker)
    (st : Live q i g j d key (atPC 0 M (4*q) e a c r) x A h)
    (v : Accumulator.Visit q key d W g j I M N X Y h k t n) :
    ∃ z B m, Visits key q Q (site pc) worker K ⟨loc pc 0,x⟩ ⟨loc pc 1,z⟩ m ∧
      Live q i g j d key (atPC 1 N (4*q) e e c r) z B k ∧ m ≤ 6+n := by
  obtain ⟨y,go,live⟩ := redirect f st rfl
  have one : y.regs 39 = 1 := live.view.regs 1
  cases v with
  | skip =>
    have eq : (Cond.eq 47 39).Holds y := live.saved.trans one.symm
    have skip : Next (width q+1) Q ⟨dispatch pc,y⟩ ⟨site pc+(trial worker).size+1,y⟩ := by
      unfold Next
      rw [step_branch f.skip,if_pos eq]
    exact ⟨_,_,_,.code ((go.trans (.single skip)).trans (reset f y _)),live.restart,by decide⟩
  | test _ p ret bit reply _ _ =>
    have ne : ¬(Cond.eq 47 39).Holds y := by
      change y.regs 47 ≠ y.regs 39; rw [live.saved,one]; decide
    have enter : Next (width q+1) Q ⟨dispatch pc,y⟩ ⟨site pc,y⟩ := by
      unfold Next
      rw [step_branch f.skip,if_neg ne]
      rfl
    have route := p.linked live.graph live.header live.mem live.words
    obtain ⟨u,C,o,call,hw,endCall,le⟩ := route.run f.call live.words limit
    have put : Next (width q+1) Q ⟨site pc+(trial worker).size,u⟩
        ⟨site pc+(trial worker).size+1,u.set 47 (u.regs 31)⟩ :=
      step_op (s:=⟨site pc+(trial worker).size,u⟩) f.back.cons.1 rfl
    have out := (live.done endCall hw p).restart
    refine ⟨_,C,_,.seq (.code (go.trans (.single enter)))
      (.seq call (.code ((show Runs _ _ _ _ 1 from .single put).trans (reset f _ _)))),?_,by omega⟩
    rw [reply.2,reply.1]
    exact out

end DFVS.Flat.LinkCarry
