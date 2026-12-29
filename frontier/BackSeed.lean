import BackList

/-! # Copying the original arcs to the first saved interval -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Layout Segment At)
open Relocate (Code)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
open Restoration (base)
variable {V : Type} {d : Indexed.Data V} {q k n m len pc K : ℕ}
    {key : V → ℕ} {x y z : Data R} {M N T A : Mem} {W : Mask V} {L : List V}

def seedArgs : List (Arg R) := [
  .const 0 0,.const 1 1,.copy 2 22,.copy 3 26,.copy 4 25,.const 5 0,.const 6 0]

def seed := Link.call (Layout.low (by decide : 6+2 ≤ R)) seedArgs Copy.program 0 47

theorem seed_good : seed.Good := Link.call_good _ _ Copy.fixed.2 _ _

theorem arcRoom (hv : d.vol ≤ q) : Fits (width q) (base q+1+2*d.es.length) := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have big := Isolate.room (b:=base q) hq (Nat.zero_le _) (by unfold base; omega)
  simp only [Isolate.stride,Nat.zero_add,one_mul] at big
  unfold Indexed.Data.vol at hv
  exact big.of_le (by omega)

theorem seedCopy (s : Setup x q k d.vs.length d.es.length len K)
    (mem : x.mem = pair (width q) M A) (hm : Words (width q) M) (hv : d.vol ≤ q)
    (a : Copy.Copied (width q) M N (8*q+2*d.vs.length) (base q+1) (Induce.arcs key d)) :
    ∃ y, seed.RunsTo (width q+1) x y (2*(12*d.es.length+2)+9) ∧
      y.mem = pair (width q) N A ∧ Setup y q k d.vs.length d.es.length len K ∧
      y.regs 47 = base q+1+2*d.es.length ∧ Words (width q) N := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw := WorkTransfer.room hq
  have span := arcRoom hv
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q+1) x seedArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,seedArgs,fits_one,fits_zero]
  let i := 8*q+2*d.vs.length
  let u := base q+1
  let m := 2*d.es.length
  have ho := hw.of_le (show 1 ≤ 14*q by omega)
  have hx := Copy.bounded (i:=i) (j:=u) (len:=m) hm ho
    (hw.of_le (by unfold i m; omega)) span (.refl _)
  have reg (r : Fin 6) :
      (Arg.eval x seedArgs).regs ((Layout.low (by decide : 6+2 ≤ R)).reg r) =
        (Copy.entry M i u m).data.regs r := by
    fin_cases r <;> first | rfl | simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,seedArgs,
      Function.update,s.first,s.arcs,s.last,Layout.low,Copy.entry,Copy.Bank.data,Fin.ext_iff,R,i,u,m]
  obtain ⟨c,r⟩ := a.trace
  rw [show (Induce.arcs key d).length = m from Induce.length_words _ _] at r
  let t : Copy.Bank := ⟨N,i+m,i+m,u+m,c⟩
  have stop : step (width q) Copy.program ⟨6,t.data⟩ = .halt (u+m) :=
    step_halt (s:=⟨6,t.data⟩) (i:=4) rfl
  obtain ⟨y,go,m',out,f⟩ := bank (out:=47) (by decide) (by decide) (by decide) (by decide)
    Copy.fixed.2.2 ok mem hx reg rfl r stop
  rw [Link.ticks,show seedArgs.length = 7 from rfl,Nat.add_comm 7,Nat.add_assoc,
    show 6*m+1+1 = 12*d.es.length+2 by unfold m; omega] at go
  exact ⟨y,go,m',s.frame f,out,a.fits hm ho⟩

end DFVS.Flat.Back
