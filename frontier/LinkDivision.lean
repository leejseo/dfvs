import LinkAcyclic

/-! # The four acyclicity tests and their division selector

The selector consumes the four returned bits from registers 36..39.
Its local registers 7 and 8 remain available beside the side code
returned in register 25.
-/
namespace DFVS.Flat.LinkDivision
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (Words GraphAt BankAt width Keep)
open Pivot (base)
open LinkBanks (StateAt Loc)
open LinkFlow (Keeps)
open Indexed (Mask zero)
open LinkAcyclic (test Frame)
open Regions (choice masks)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {S B R Y : Mask V}
  {q k j : ℕ} {x y z : Data 48} {l r u v : Bool}

def selArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.const 2 2,.copy 3 36,.copy 4 37,.copy 5 38,.copy 6 39,
  .copy 7 26,.const 8 0,.const 9 0]

def select := Link.call (Layout.low (by decide : 9+2 ≤ 48)) selArgs Regions.program 0 25

def decideMasks :=
  ((((test 18 36).seq (test 19 37)).seq (test 20 38)).seq (test 21 39)).seq select

def evaluate := LinkRegions.prepare.seq decideMasks

theorem good : evaluate.Good := by
  have sel : select.Good := Link.call_good _ _ Regions.fixed.2 _ _
  have a := (LinkAcyclic.good 18 36).seq (LinkAcyclic.good 19 37)
  exact LinkRegions.good.seq (((a.seq (LinkAcyclic.good 20 38)).seq (LinkAcyclic.good 21 39)).seq sel)

def code (y : Data 48) : Regions.Choice := ⟨y.regs 25,y.regs 7,y.regs 8⟩

theorem select_run (s : StateAt y d key q k j) (hq : 0 < q) (hk : k ≤ q)
    (hl : y.regs 36 = l.toNat) (hr : y.regs 37 = r.toNat)
    (hu : y.regs 38 = u.toNat) (hv : y.regs 39 = v.toNat) :
    ∃ z t, select.RunsTo (width q) y z t ∧ t ≤ 24 ∧ z.mem = y.mem ∧
      Keeps y z ∧ code z = Regions.choose k l r u v := by
  have hi := Pivot.room hq
  have fits : Fits (width q) k := hi.of_le (by omega)
  have ok : Arg.Safe (width q) y selArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,selArgs]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  let L := Layout.low (by decide : 9+2 ≤ 48)
  let a := Regions.entry y.mem k l r u v
  have ha : a.data.Bounded (width q) :=
    Regions.bounded s.words fits (hi.of_le (by omega)) (.refl _)
  have view : Link.View L (width q) 0 a.data (Arg.eval y selArgs) := by
    refine ⟨?_,rfl,fun i _ => by rw [Arg.mem,Nat.zero_add]; rfl⟩
    intro i
    fin_cases i <;> first | rfl | simp [a,Regions.entry,Regions.regs,L,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,selArgs,Function.update,s.budget,hl,hr,hu,hv]
  obtain ⟨_,_,le,go,stop⟩ := (Regions.select fits y.mem l r u v).trace
  obtain ⟨z,run,post⟩ := Link.invoke (by simp : 0+2^width q ≤ 2^width q)
    Regions.fixed.2.2 ok ha view go stop 25
  refine ⟨z,_,run,?_,post.native rfl ha go,?_,?_⟩
  · rw [Link.ticks,show selArgs.length = 10 from rfl]
    omega
  · intro i hi
    apply post.away i (by omega)
    · exact fun e => by have he := congrArg Fin.val e; simp only [L,Layout.low] at he; omega
    · exact fun r e => by have he := congrArg Fin.val e; simp only [L,Layout.low] at he; omega
    have small : ∀ a ∈ selArgs, a.dest.val < 26 := by simp [selArgs,Arg.dest]
    exact fun a h e => by have := small a h; omega
  · unfold code
    rw [post.reg]
    obtain ⟨m,vw,_,_,rfl⟩ := post.data
    exact congrArg₂ (Regions.Choice.mk (Regions.choose k l r u v).side)
      (show (m.set 25 _).regs 7 = (Regions.choose k l r u v).budget from vw.regs 7)
      (show (m.set 25 _).regs 8 = (Regions.choose k l r u v).keep from vw.regs 8)

variable [Fintype V] [DecidableEq V]

theorem decide_run (h : LinkRegions.Prepared x y d key q k j S B R Y)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q) :
    ∃ z t, decideMasks.RunsTo (width q) y z t ∧
      t ≤ 24*Regions.testTime d (masks d S B R Y)+24 ∧
      StateAt z d key q k j ∧ Frame q y z ∧ code z = choice d k (masks d S B R Y) := by
  obtain ⟨a,_,g₁,c₁,h₁⟩ := LinkAcyclic.execute h.out hd hn hv 36 (by decide) (by decide)
    (by decide : 18 < 180) h.left
  obtain ⟨b,_,g₂,c₂,h₂⟩ := LinkAcyclic.execute h₁.out hd hn hv 37 (by decide) (by decide)
    (by decide : 19 < 180) (h₁.frame.bank h.right (by decide))
  have f₂ := h₁.frame.trans h₂.frame
  obtain ⟨c,_,g₃,c₃,h₃⟩ := LinkAcyclic.execute h₂.out hd hn hv 38 (by decide) (by decide)
    (by decide : 20 < 180) (f₂.bank h.restL (by decide))
  have f₃ := f₂.trans h₃.frame
  obtain ⟨e,_,g₄,c₄,h₄⟩ := LinkAcyclic.execute h₃.out hd hn hv 39 (by decide) (by decide)
    (by decide : 21 < 180) (f₃.bank h.restR (by decide))
  have f₄ := f₃.trans h₄.frame
  have l := (h₄.other 36 (by decide) (by decide)).trans
    ((h₃.other 36 (by decide) (by decide)).trans
    ((h₂.other 36 (by decide) (by decide)).trans h₁.flag))
  have r := (h₄.other 37 (by decide) (by decide)).trans
    ((h₃.other 37 (by decide) (by decide)).trans h₂.flag)
  have u := (h₄.other 38 (by decide) (by decide)).trans h₃.flag
  obtain ⟨z,_,g₅,c₅,mem,keep,v⟩ := select_run h₄.out (lt_of_lt_of_le (Nat.succ_pos _) hv) hk l r u h₄.flag
  have run := (((g₁.seq g₂).seq g₃).seq g₄).seq g₅
  refine ⟨z,_,run,?_,⟨LinkForward.same h₄.out.toLoc keep,mem.symm ▸ h₄.out.words,
    mem.symm ▸ h₄.out.graph⟩,?_,v⟩
  · unfold Regions.testTime
    omega
  exact ⟨by rw [mem]; exact f₄.low,by rw [mem]; exact f₄.middle,by rw [mem]; exact f₄.stack,
    by rw [mem]; exact f₄.high⟩

structure Computed (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (S B R Y : Mask V) : Prop where
  out : StateAt z d key q k j
  low : ∀ i, i < 5*q → z.mem i = y.mem i
  keep : Keep y.mem z.mem (12*q) (base q)
  high : ∀ i, base q+23*q ≤ i → z.mem i = y.mem i
  sep : BankAt z.mem key (masks d S B R Y).nextS (base q+16*q)
  left : BankAt z.mem key (masks d S B R Y).left (base q+18*q)
  right : BankAt z.mem key (masks d S B R Y).right (base q+19*q)
  restL : BankAt z.mem key (masks d S B R Y).restL (base q+20*q)
  restR : BankAt z.mem key (masks d S B R Y).restR (base q+21*q)
  middle : BankAt z.mem key (masks d S B R Y).nextB (base q+22*q)
  flag : code z = choice d k (masks d S B R Y)
  read : Regions.decode (masks d S B R Y) (code z) = (d.regions k S B R Y).val

theorem execute (s : StateAt y d key q k j) (hd : d.Valid)
    (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (a0 : BankAt y.mem key R 0) (a1 : BankAt y.mem key Y q)
    (a6 : BankAt y.mem key B (6*q)) (a7 : BankAt y.mem key S (7*q)) :
    ∃ z t, evaluate.RunsTo (width q) y z t ∧ t ≤ 32*(d.regions k S B R Y).time ∧
      Computed y z d key q k j S B R Y := by
  obtain ⟨a,g,p⟩ := LinkRegions.execute s hd hn hv a0 a1 a6 a7
  obtain ⟨z,t,go,le,u,fr,ok⟩ := decide_run p hd hn hv hk
  refine ⟨z,_,g.seq go,?_,u,?_,?_,?_,fr.bank p.sep (by decide),fr.bank p.left (by decide),
    fr.bank p.right (by decide),fr.bank p.restL (by decide),fr.bank p.restR (by decide),
    fr.bank p.middle (by decide),ok,?_⟩
  · rw [Regions.time_eq hd]
    have := LinkRegions.time_le d R Y
    omega
  · intro i l
    exact (fr.low i l).trans (p.frame i (.inl (by omega)))
  · intro i l b
    exact (fr.stack i l b).trans (p.frame i (.inl (by omega)))
  · intro i b
    exact (fr.high i (by omega)).trans (p.frame i (.inr b))
  rw [ok]
  exact Regions.agreement hd k S B R Y

end DFVS.Flat.LinkDivision
