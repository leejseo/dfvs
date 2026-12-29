import LinkPathDrive
import CutBridge

/-! # A fixed program for a ticket with either initial query convention -/
namespace DFVS.Flat.LinkPath
open Cslib.WordRAM
open Link (Segment At loc)
open CutControl (Bank config mode entry Driven)
open Slots (width Words)
open Indexed (Mask)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W S T U : Mask V}
  {y z : Data 66} {q p w u j pc : ℕ} {a : CutControl.Config} {b : Bank} {g : Bool}
  {Q : Program .standard 66} {M N : Mem}

theorem Ready.store (s : Ready y a b) (v : ℕ) : Ready (y.set layout.temp v) a b := by
  have h := (s.state.view 0).temp v
  refine ⟨⟨h.regs,h.base,s.state.mem⟩,?_,?_⟩
  · exact (Function.update_of_ne (show (64 : Fin 66) ≠ layout.temp by decide) v y.regs).trans s.exponent
  · exact (Function.update_of_ne (show (65 : Fin 66) ≠ layout.temp by decide) v y.regs).trans s.ctrl

variable [DecidableEq V] [Fintype V]

def pathFee (d : Indexed.Data V) (W S T U : Mask V) (p j : ℕ) (g : Bool) :=
  (CutPath.side d W S T U p j).ram + CutLoad.excess d (mode g) + 9

theorem drive (h : At Q pc ((path g).code pc)) (hd : d.Valid) (hv : d.vol ≤ q)
    (hp : p ≤ 2*q) (hw : width q ≤ w) (hu : u ≤ w) (hy : y.Bounded w)
    (s : Ready y (config d q p g) (entry M p j)) (hm : Words (width q) M)
    (e : Driven u q M N key d W S T U p j g) :
    ∃ z n b, Runs w Q ⟨pc,y⟩ ⟨pc+(path g).size,z⟩ n ∧
      Ready z (config d q p g) b ∧ b.mem = N ∧ Words (width q) N ∧
      z.regs 63 = (d.side W S T U p j).val.isSome.toNat ∧
      n ≤ 20*pathFee d W S T U p j g := by
  obtain ⟨b,t,r,mem,f,le⟩ := e.result
  have pl : PlacedAt Q pc g := LinkPorts.place h
  obtain ⟨z,n,run,out,words,l⟩ := replay pl hd hv hp hw hu hy s hm r
  have close := LinkPorts.halt pl.header out.state f w
  refine ⟨_,_,b,run.trans close,out.store _,mem,mem ▸ words,Function.update_self layout.temp _ z.regs,?_⟩
  unfold pathFee
  omega

def program (g : Bool) := (path g).close 63

theorem fixed (g : Bool) : Link.Fixed (program g) := Segment.close_fixed (path_good g) 63

theorem execute (hd : d.Valid) (hv : d.vol ≤ q)
    (hp : p ≤ 2*q) (hw : width q ≤ w) (hu : u ≤ w) (hy : y.Bounded w)
    (s : Ready y (config d q p g) (entry M p j)) (hm : Words (width q) M)
    (e : Driven u q M N key d W S T U p j g) :
    ∃ z n, Runs w (program g) ⟨0,y⟩ ⟨(path g).size,z⟩ n ∧ z.mem = N ∧
      Executes w (program g) ⟨0,y⟩ (d.side W S T U p j).val.isSome.toNat (n+1) ∧
      n+1 ≤ 20*pathFee d W S T U p j g + 1 := by
  have h : At (program g) 0 ((path g).code 0 ++ [.halt 63]) := At.whole _
  obtain ⟨z,n,b,run,r,mem,_,flag,le⟩ := drive h.left hd hv hp hw hu hy s hm e
  have last := h.right.single
  rw [(path g).length] at last
  have stop := step_halt (w := w) (s := ⟨0+(path g).size,z⟩) last
  simp only [flag] at stop
  exact ⟨z,n,by rwa [Nat.zero_add] at run,r.state.mem.trans mem,
    Executes.of_runs run (Executes.halt stop),Nat.add_le_add_right le 1⟩

end DFVS.Flat.LinkPath
