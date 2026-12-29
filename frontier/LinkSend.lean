import LinkCheck

/-! # From a proper guess to the ticket worker's arguments -/
namespace DFVS.Flat.LinkTrial
open Cslib.WordRAM
open Link (Arg Segment Layout)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask diff)
variable {V : Type} {d : Indexed.Data V} {q i j g : ℕ} {M N A B : Mem}
    {y z : Data 48} {key : V → ℕ} {W I R : Mask V}

def sendArgs : List (Arg 48) := [
  .bin .sub 32 27 8,.copy 33 9,
  .const 0 0,.const 1 0,.const 2 0,.const 3 0,.const 4 0,.const 5 0,
  .const 6 0,.const 7 0,.const 8 0,.const 9 0,.const 10 0,.const 11 0,
  .copy 12 21,.copy 13 22,.copy 14 23,.copy 15 24,.copy 16 25,
  .const 17 0,.const 18 0,.const 19 0]

def sendLayout := Layout.low (by decide : 19+2 ≤ 48)
def send := Link.call sendLayout sendArgs LinkTransfer.program 0 31

theorem send_good : send.Good := Link.call_good _ _ LinkTransfer.fixed.2 _ _

set_option maxHeartbeats 800000 in
theorem sendView (h : Header y d q i g j) (mem : y.mem = pair (width q) M A) :
    Link.View sendLayout (width q+1) 0 (GuessWork.entry q i M A d) (Arg.eval y sendArgs) := by
  refine ⟨?_,rfl,?_⟩
  · intro r
    fin_cases r <;> simp [sendLayout,Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,
      sendArgs,Function.update,GuessWork.entry,h.cap,h.verts,h.arcs,h.src,h.bits]
  · intro a _
    rw [Nat.zero_add,Arg.mem,mem]; rfl

set_option maxHeartbeats 1200000 in
theorem runSend (h : Header y d q i g j) (mem : y.mem = pair (width q) M A)
    (hm : Words (width q) M) (ha : Words (width q) A) (hv : d.vol ≤ q)
    (hi : Fits (width q) (i+2*d.es.length)) (hj : j ≤ q)
    (s : Status y d W I j)
    (t : LinkTransfer.Sent q i (GuessWork.entry q i M A d) M A B key d I R) :
    ∃ z, send.RunsTo (width q+1) y z (2*LinkTransfer.time d I+24) ∧
      z.mem = pair (width q) M B ∧ z.regs 31 = LinkTransfer.endGraph q d I ∧
      z.regs 32 = j-(d.card I).val ∧ z.regs 33 = (d.card (diff W I)).val ∧ Keeps y z := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have ok : Arg.Safe (width q+1) y sendArgs := by
    have f : Fits (width q+1) (j-(d.card I).val) :=
      ((WorkTransfer.room hq).of_le (by omega)).mono (by omega)
    simp [Arg.Safe,Arg.safe,sendArgs,Arg.value,h.budget,s.count,f,fits_zero]
  have hx := GuessWork.bounded hv hm ha hi
  obtain ⟨a,go,e,_,v,_⟩ := t.trace
  have stop : step (width q+1) LinkTransfer.program ⟨116,a⟩ =
      .halt (LinkTransfer.endGraph q d I) := by
    rw [← v]; exact step_halt (s:=⟨116,a⟩) (i:=18) rfl
  obtain ⟨z,r,u⟩ := Link.invoke (by rw [Nat.zero_add]) LinkTransfer.fixed.2.2 ok hx
    (sendView h mem) go stop 31
  have nt : Link.ticks sendArgs (LinkTransfer.time d I-1+1) =
      2*LinkTransfer.time d I+24 := by
    rw [Link.ticks,show sendArgs.length = 22 by rfl]
    unfold LinkTransfer.time; omega
  refine ⟨z,nt ▸ r,(u.native mem hx go).trans e,u.reg,?_,?_,
    frame u (by decide) (by decide) (by decide) (by decide)⟩
  · obtain ⟨_,_,fr,_,rfl⟩ := u.data
    rw [Data.set_regs,Function.update_of_ne (by decide : (32:Fin 48) ≠ 31),
      fr.regs 32 (by decide) (by decide)]
    change y.regs 27 - y.regs 8 = _
    rw [h.budget,s.count]
  · obtain ⟨_,_,fr,_,rfl⟩ := u.data
    rw [Data.set_regs,Function.update_of_ne (by decide : (33:Fin 48) ≠ 31),
      fr.regs 33 (by decide) (by decide)]
    exact s.rest

end DFVS.Flat.LinkTrial
