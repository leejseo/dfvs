import LinkSubgraph
import LinkRegions

/-! # From a high mask bank to a child graph and its exact end cursors -/
namespace DFVS.Flat.LinkFilter
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (Words GraphAt BankAt WritesIn width)
open Pivot (base)
open LinkBanks (StateAt Loc)
open LinkFlow (Keeps)
open Induce (childKey pack result)
open Indexed (Mask)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {A : Mask V}
  {q k j m l : ℕ} {y z : Data 48}

def copyArgs (m l : ℕ) : List (Arg 48) := [
  .const 0 1,.copy 1 28,.copy 2 31,.const 3 m,.bin .mul 3 3 27,.bin .add 3 34 3,
  .const 4 l,.bin .mul 4 4 27,.const 5 0,.const 6 0,.const 7 0,.const 8 0]

def copy (m l : ℕ) :=
  Link.call (Layout.low (by decide : 8+2 ≤ 48)) (copyArgs m l) Scatter.program 0 0

theorem copy_good (m l : ℕ) : (copy m l).Good := Link.call_good _ _ Scatter.fixed.2 _ _

def copyTime (d : Indexed.Data V) := 18*d.vs.length+18

theorem transfer (h : StateAt y d key q k j) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hm : m < 180) (hl : l < 8)
    (a : BankAt y.mem key A (base q+m*q)) :
    ∃ z, (copy m l).RunsTo (width q) y z (copyTime d) ∧
      StateAt z d key q k j ∧ Keeps y z ∧ WritesIn y.mem z.mem (l*q) (l*q+q) ∧
      BankAt z.mem key A (l*q) := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have low := Pivot.low hq
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have ls := Nat.mul_le_mul_right q hm
  have lt := Nat.mul_le_mul_right q hl
  rw [Nat.succ_mul] at ls lt
  have ok : Arg.Safe (width q) y (copyArgs m l) := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,copyArgs,Function.update,h.volume,h.base]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  obtain ⟨N,c⟩ := Scatter.copy hd hn.lt hn.inj (.inr (by omega)) (.inr lt)
    (hi.of_le (by unfold Indexed.Data.vol at hv; omega))
    (hi.of_le (by omega)) (hi.of_le (by omega)) h.graph.diagonal a
  let x := Scatter.entry y.mem d (8*q) (base q+m*q) (l*q)
  have hx : x.data.Bounded (width q) := by
    refine ⟨?_,h.words⟩
    intro r
    unfold Indexed.Data.vol at hv
    fin_cases r <;> apply hi.of_le <;> simp [x,Scatter.entry,Scatter.bank] <;> omega
  have reg (r : Fin 8) :
      (Arg.eval y (copyArgs m l)).regs ((Layout.low (by decide : 8+2 ≤ 48)).reg r) =
      x.data.regs r := by
    fin_cases r <;> first | rfl | simp [x,Scatter.entry,Scatter.bank,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,copyArgs,Function.update,h.volume,h.diag,h.arcpos,h.base]
  obtain ⟨p,go,mem,val⟩ := c.trace
  have stop : step (width q) Scatter.program ⟨9,p⟩ = .halt 1 := by
    rw [step_halt (s := ⟨9,p⟩) (i := 0) rfl]; exact congrArg Outcome.halt val
  obtain ⟨z,run,_,eq,fr⟩ := Link.native (limit := 26) (by decide : 8+2 ≤ 48) (by decide)
    (by simp [copyArgs,Arg.dest]) Scatter.fixed.2.2 ok hx reg rfl rfl go stop 0
  have me : z.mem = N := eq.trans mem
  clear mem
  subst N
  rw [Link.ticks,show (copyArgs m l).length = 12 from rfl,show 12+2*(9*d.vs.length+1+1)+2 =
    copyTime d by unfold copyTime; omega] at run
  exact ⟨z,run,⟨h.toLoc.frame (by decide) fr,c.fits h.words (hi.of_le (by omega)),
    Block.HoldsList.frame h.graph (fun i t _ => c.frame i (.inr (lt.trans t)))⟩,
    fun i h => fr i h (by omega),c.frame,c.written⟩

def args : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 28,.copy 3 31,.copy 4 30,.const 5 10,.bin .mul 5 5 27,
  .const 6 0,.const 7 0,.const 8 0,.const 9 0,.const 10 0,.const 11 5,.bin .mul 11 11 27,
  .const 12 0]

def setupArgs : List (Arg 48) := [
  .copy 17 34,.copy 19 27,.const 20 10,.bin .mul 20 20 27,.bin .sub 21 7 20,.copy 23 7]

def restrict := Link.call (Layout.low (by decide : 12+2 ≤ 48)) args Induce.program 0 22

def filter := restrict.seq (Segment.assignments setupArgs)

theorem good : filter.Good :=
  Segment.Good.seq (Link.call_good _ _ Induce.fixed.2 _ _) (Segment.assignments_good _)

variable [Fintype V]

structure Child (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q : ℕ) (A : Mask V) : Prop where
  words : Words (width q) z.mem
  frame : WritesIn y.mem z.mem (10*q) (12*q)
  same : Keeps y z
  graph : GraphAt z.mem (childKey key A) (d.induce A).val (10*q)
  regs : LinkRanks.AtRows z q (base q) (10*q) (d.induce A).val.vs.length (d.induce A).val.es.length

set_option maxHeartbeats 900000 in
theorem execute (h : StateAt y d key q k j) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (a : BankAt y.mem key A (5*q)) :
    ∃ z t, filter.RunsTo (width q) y z t ∧ t ≤ 23+32*d.vol ∧ Child y z d key q A := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := Pivot.room hq
  have low := Pivot.low hq
  have small := hv
  unfold Indexed.Data.vol at small
  have bound : (pack key d).length ≤ 2*q := (Slots.length_le _ _).trans (by omega)
  have mark : Induce.Marks y.mem key A (5*q) (8*q) :=
    ⟨fun v => by have := hn.lt v; omega,a⟩
  obtain ⟨N,p⟩ := Induce.produce (j := 10*q) d mark h.graph (by omega) (hi.of_le (by omega))
  let child := (d.induce A).val
  let L := Layout.low (by decide : 12+2 ≤ 48)
  let x := (Induce.entry y.mem d (8*q) (10*q) (5*q)).data
  have hx : x.Bounded (width q) :=
    Induce.bounded h.words (by omega) (by omega) (hi.of_le (by omega)) (hi.of_le (by omega)) (.refl _)
  have ok : Arg.Safe (width q) y args := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,args,Function.update,h.volume]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  have view : Link.View L (width q) 0 x (Arg.eval y args) := by
    refine ⟨?_,rfl,fun i _ => by rw [Arg.mem,Nat.zero_add]; rfl⟩
    intro r
    fin_cases r <;> first | rfl | simp [x,Induce.entry,Induce.Bank.data,L,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,args,Function.update,h.volume,h.diag,h.arcpos,h.endpos]
  obtain ⟨b,t,run,le,mem,mid,last⟩ := p.trace
  have stop : step (width q) Induce.program ⟨21,b.data⟩ = .halt b.j :=
    step_halt (s := ⟨21,b.data⟩) (i := 5) rfl
  obtain ⟨u,go,post⟩ := Link.invoke (s := ⟨0,x⟩) (by simp : 0+2^width q ≤ 2^width q)
    Induce.fixed.2.2 ok hx view run stop 22
  have eq : u.mem = N := (post.native (s := ⟨0,x⟩) rfl hx run).trans mem
  clear mem
  subst N
  have fr : Keeps y u := by
    intro i hi
    apply post.away i (by omega)
    · exact fun e => by have he := congrArg Fin.val e; simp only [L,Layout.low] at he; omega
    · exact fun r e => by have he := congrArg Fin.val e; simp only [L,Layout.low] at he; omega
    have small : ∀ a ∈ args, a.dest.val < 26 := by simp [args,Arg.dest]
    exact fun a h e => by have := small a h; omega
  have ptr : u.regs 7 = 10*q+2*child.vs.length := by
    rw [Induce.length_vertices] at mid
    obtain ⟨m,hv,_,_,rfl⟩ := post.data
    exact (hv.regs 7).trans mid
  have endpos : u.regs 22 = 10*q+2*child.vs.length+2*child.es.length := by
    rw [post.reg,last,result,Induce.length_pack,Nat.add_assoc]
  have uq := (LinkForward.same h.toLoc fr).volume
  have un := (LinkForward.same h.toLoc fr).base
  have ok' : Arg.Safe (width q) u setupArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,setupArgs,Function.update,uq,ptr]
    have := (RegionTest.sizes d A).1
    unfold child
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  have finish := Segment.assign ok'
  have childNames : Keys.Names (childKey key A) q :=
    ⟨Induce.injective hn.inj _,fun v => hn.lt v.val⟩
  have words : Words (width q) u.mem := Slots.pack_fits h.words p.written
    (fun v hv => hi.of_le ((Slots.small childNames.lt child v hv).le.trans (by omega)))
  have hs := Induce.result_le key d A
  have same : Keeps u (Arg.eval u setupArgs) :=
    fun i h => Arg.away _ _ _ (by simp [setupArgs,Arg.dest]; omega)
  refine ⟨_,_,go.seq finish,?_,words,fun i hi => p.written.away _ (by omega),fr.trans same,
    p.written.held,un,uq,?_,?_,endpos,ptr⟩
  · rw [Link.ticks,show args.length = 15 from rfl,show setupArgs.length = 6 from rfl]
    omega
  all_goals simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,setupArgs,Function.update,uq,ptr,child]

end DFVS.Flat.LinkFilter
