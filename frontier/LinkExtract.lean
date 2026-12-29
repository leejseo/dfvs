import LinkSelect

/-! # Returning the actual terminal-list endpoint in a protected register -/
namespace DFVS.Flat.LinkExtract
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open Pivot (base)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {T : Mask V}
  {q k j : ℕ} {y z : Data 48} {N : Mem}

def args : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 28,.copy 3 31,.const 4 0,.const 5 12,.bin .mul 5 5 27,
  .const 6 0,.const 7 0,.const 8 0,.const 9 0,.const 10 0,.const 11 0,.const 12 0,
  .const 13 0]

def extract := Link.call (Layout.low (by decide : 13+2 ≤ 48)) args Reinsert.program 0 47

theorem good : extract.Good := Link.call_good _ _ Reinsert.fixed.2 _ _

set_option maxHeartbeats 750000 in
theorem execute (s : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (h : Reinsert.Extracted (width q) y.mem N key d T (8*q) 0 (12*q)) :
    ∃ z, extract.RunsTo (width q) y z (17+2*Reinsert.listTime d T) ∧
      Loc z d q k (12*q+(d.vs.filter T).length) ∧ z.mem = N ∧ Words (width q) z.mem := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := NetMasks.room hq
  have ok : Arg.Safe (width q) y args := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,args,Function.update,s.volume]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let x := Reinsert.listEntry y.mem d (8*q) 0 (12*q)
  have hx : x.data.Bounded (width q) := by
    refine ⟨?_,hm⟩
    intro i
    unfold Indexed.Data.vol at hv
    fin_cases i <;> apply hi.of_le <;> simp [x,Reinsert.listEntry,Reinsert.Bank.data] <;> omega
  have reg (r : Fin 13) :
      (Arg.eval y args).regs ((Layout.low (by decide : 13+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,Reinsert.listEntry,Reinsert.Bank.data,Layout.low,
      Arg.eval,Arg.assign,Arg.value,Arg.dest,args,Function.update,s.volume,s.diag,s.arcpos]
  obtain ⟨a,b,r,go⟩ := h.trace
  let e := 8*q+2*d.vs.length
  let u : Reinsert.Bank := ⟨N,e,e,0,12*q+(Reinsert.keys key d T).length,0,0,0,a,b,r,0⟩
  have stop : step (width q) Reinsert.program ⟨23,u.data⟩ =
      .halt (12*q+(Reinsert.keys key d T).length) := step_halt (s := ⟨23,u.data⟩) (i := 5) rfl
  obtain ⟨z,run,val,mem,f⟩ := Link.native (limit := 26) (by decide : 13+2 ≤ 48) (by decide)
    (by simp [args,Arg.dest]) Reinsert.fixed.2.2 ok hx reg rfl rfl go stop 47
  rw [Link.ticks,show args.length = 15 from rfl,show 15+2*(8*d.vs.length+3*(d.list T).val.length+2+1)+2 =
    17+2*Reinsert.listTime d T by unfold Reinsert.listTime; omega] at run
  rw [Reinsert.keys,List.length_map,Indexed.Data.val_list] at val
  refine ⟨z,run,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,val⟩,mem,?_⟩
  · exact (f 26 (by decide) (by decide)).trans s.budget
  · exact (f 27 (by decide) (by decide)).trans s.volume
  · exact (f 28 (by decide) (by decide)).trans s.diag
  · exact (f 29 (by decide) (by decide)).trans s.size
  · exact (f 30 (by decide) (by decide)).trans s.endpos
  · exact (f 31 (by decide) (by decide)).trans s.arcpos
  · exact (f 32 (by decide) (by decide)).trans s.exponent
  · exact (f 33 (by decide) (by decide)).trans s.ctrl
  · exact (f 34 (by decide) (by decide)).trans s.base
  · exact (f 35 (by decide) (by decide)).trans s.wire
  · rw [mem]; exact (go.bounded hx).2

end DFVS.Flat.LinkExtract
