import LinkVisit

/-! # All intersection guesses in a single control loop -/
namespace DFVS.Flat.LinkCarry
open Cslib.WordRAM
open Link (Segment At loc)
open LinkTrial (trial Visits)
open Slots (width Words)
open Induce (Mem)
open SubsetLoop (atPC)
open Indexed (Mask)
variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
    {q i pc g j n h l e c r k t : ℕ} {Q : Program .standard 48} {worker : Segment 48}
    {key : V → ℕ} {A B M N : Mem} {x y z : Data 48} {W : Mask V}
    {X Y : Option (Mask V)} {xs : List (Mask V)} {s u : State 7}

theorem iterate {K : ℕ} (limit : (d.card W).val+j ≤ K) (f : Block Q pc worker) (st : Live q i g j d key s x A h)
    (tr : Accumulator.Trace q key d W g j s u X Y h k xs l t n) :
    ∃ z B m, Visits key q Q (site pc) worker K ⟨loc pc s.pc,x⟩ ⟨loc pc u.pc,z⟩ m ∧
      Live q i g j d key u z B k ∧ m ≤ 2*l+4*xs.length+n := by
  induction tr generalizing x A with
  | visit _ action _ =>
    obtain ⟨z,B,m,a,v,le⟩ := visit limit f st action
    exact ⟨z,B,m,a,v,by rw [List.length_singleton]; omega⟩
  | raise lt run =>
    obtain ⟨z,r,v⟩ := carry (b:=1) f st rfl lt rfl run
    exact ⟨z,_,_,.code r,v,le_rfl⟩
  | lower lt run =>
    obtain ⟨z,r,v⟩ := carry (b:=0) f st rfl lt rfl run
    exact ⟨z,_,_,.code r,v,le_rfl⟩
  | seq _ _ a b =>
    obtain ⟨_,_,_,r,v,le⟩ := a st
    obtain ⟨z,B,m,t,w,le'⟩ := b v
    exact ⟨z,B,_,r.seq t,w,by rw [List.length_append]; omega⟩

omit [Fintype V] [DecidableEq V] in
theorem finish (f : Block Q pc worker)
    (st : Live q i g j d key (atPC 1 M (4*q) e (4*q) c r) x A h) :
    ∃ z, Runs (width q+1) Q ⟨loc pc 1,x⟩ ⟨pc+(visits worker).size,z⟩ 4 ∧
      z.mem = WorkMemory.pair (width q) M A ∧ z.regs 47 = h ∧ LinkTrial.Header z d q i g j := by
  let y := SubsetLoop.regs M (4*q) e (4*q) c r
  have go : Next (width q) counter ⟨1,y⟩ ⟨10,y⟩ := by
    unfold Next
    rw [step_branch (s:=⟨1,y⟩) (t:=10) (c:=.eq 4 2) rfl,if_pos
      (show (Cond.eq 4 2).Holds y from rfl)]
  have stop : step (width q) counter ⟨10,y⟩ = .halt 1 :=
    step_halt (s:=⟨10,y⟩) (i:=1) rfl
  have rm : 0+2^width q ≤ 2^(width q+1) := by rw [pow_succ]; omega
  obtain ⟨z,r,_,v,fr⟩ := f.linked.terminal rm fixed.2.2 st.small st.view (.single go) stop
  refine ⟨z,?_,preserve st fr v,(protect fr 47 (by decide)).trans st.saved,after st.header fr⟩
  simp only [visits,← Nat.add_assoc]
  exact r

end DFVS.Flat.LinkCarry
