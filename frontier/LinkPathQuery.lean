import LinkPathMasks
import CutControl

/-! # Linked query including all mask moves and the return flag -/
namespace DFVS.Flat.LinkPath
open Cslib.WordRAM
open Link (Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc copy copyTime)
open CutLoad (Mode Moves Query)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W S T U I D : Mask V}
  {q k j : ℕ} {y z : Data 48} {N : Mem} {r : Mode}

def setup : Mode → Segment 48
  | .cut => (((((copy 14 0).seq (copy 22 1)).seq (minus 14 14 2)).seq
      (copy 21 3)).seq (minus 14 14 4)).seq (minus 14 14 5)
  | .gate => (((((copy 14 0).seq (minus 22 20 1)).seq (copy 23 2)).seq
      (minus 14 14 3)).seq (minus 14 14 4)).seq (minus 14 14 5)
  | .child => (copy 0 4).seq (copy 14 0)

def prepareTime (d : Indexed.Data V) : Mode → ℕ
  | .cut => copyTime d + copyTime d + minusTime d + copyTime d + minusTime d + minusTime d
  | .gate => copyTime d + minusTime d + copyTime d + minusTime d + minusTime d + minusTime d
  | .child => copyTime d + copyTime d

theorem setup_good (r : Mode) : (setup r).Good := by
  cases r <;> unfold setup <;>
    repeat' first | apply Segment.Good.seq | apply LinkBanks.copy_good | apply minus_good

theorem prepare (s : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (m : Moves q y.mem N key d W S T U I D r) :
    ∃ z, (setup r).RunsTo (width q) y z (prepareTime d r) ∧ Loc z d q k j ∧ z.mem = N := by
  cases m with
  | cut a b c e f g =>
    obtain ⟨x,t₁,l₁,h₁,rfl⟩ := scatter (s := 14) (t := 0) s hv hm (by decide) (by decide)
      (by simpa only [Nat.zero_mul] using a)
    obtain ⟨v,t₂,l₂,_,rfl⟩ := scatter (s := 22) (t := 1) l₁ hv h₁ (by decide) (by decide)
      (by simpa only [Nat.one_mul] using b)
    obtain ⟨u,t₃,l₃,h₃,rfl⟩ := diff l₂ hv (by decide) (by decide) (by decide) c
    obtain ⟨o,t₄,l₄,_,rfl⟩ := scatter l₃ hv h₃ (by decide) (by decide) e
    obtain ⟨w,t₅,l₅,_,rfl⟩ := diff l₄ hv (by decide) (by decide) (by decide) f
    obtain ⟨z,t₆,l₆,_,out⟩ := diff l₅ hv (by decide) (by decide) (by decide) g
    exact ⟨z,((((t₁.seq t₂).seq t₃).seq t₄).seq t₅).seq t₆,l₆,out⟩
  | gate a b c e f g =>
    obtain ⟨x,t₁,l₁,_,rfl⟩ := scatter (s := 14) (t := 0) s hv hm (by decide) (by decide)
      (by simpa only [Nat.zero_mul] using a)
    obtain ⟨v,t₂,l₂,h₂,rfl⟩ := diff (s := 22) (t := 20) (b := 1) l₁ hv
      (by decide) (by decide) (by decide) (by simpa only [Nat.one_mul] using b)
    obtain ⟨u,t₃,l₃,_,rfl⟩ := scatter l₂ hv h₂ (by decide) (by decide) c
    obtain ⟨o,t₄,l₄,_,rfl⟩ := diff l₃ hv (by decide) (by decide) (by decide) e
    obtain ⟨w,t₅,l₅,_,rfl⟩ := diff l₄ hv (by decide) (by decide) (by decide) f
    obtain ⟨z,t₆,l₆,_,out⟩ := diff l₅ hv (by decide) (by decide) (by decide) g
    exact ⟨z,((((t₁.seq t₂).seq t₃).seq t₄).seq t₅).seq t₆,l₆,out⟩
  | child a b =>
    obtain ⟨x,t₁,l₁,h₁,rfl⟩ := scatter (s := 0) (t := 4) s hv hm (by decide) (by decide)
      (by simpa only [Nat.zero_mul] using a)
    obtain ⟨z,t₂,l₂,_,out⟩ := scatter (s := 14) (t := 0) l₁ hv h₁ (by decide) (by decide)
      (by simpa only [Nat.zero_mul] using b)
    exact ⟨z,t₁.seq t₂,l₂,out⟩

def query (r : Mode) := (setup r).seq core
theorem query_good (r : Mode) : (query r).Good := (setup_good r).seq core_good

variable [Fintype V] [DecidableEq V]

theorem query_run (s : Loc y d q k j) (hk : k ≤ 2*q) (hm : Words (width q) y.mem)
    (m : Query q y.mem N key d W S T U k I D r) :
    ∃ z t, (query r).RunsTo (width q) y z t ∧
      t ≤ prepareTime d r + coreCost d k (d.query W S T U k I D).val.isSome ∧
      z.mem = N ∧ z.regs 25 = (d.query W S T U k I D).val.isSome.toNat := by
  obtain ⟨H,B,C,X,Y,u,ok,b,a,c,e,l,f,rfl,g⟩ := m.trace
  obtain ⟨x,first,loc,rfl⟩ := prepare s m.output.hv hm a
  obtain ⟨z,t,last,le,mem,flag⟩ := solve loc m.output.hv hk c e l f g
  exact ⟨z,_,first.seq last,Nat.add_le_add_left le _,mem,flag⟩

end DFVS.Flat.LinkPath
