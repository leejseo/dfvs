import RecArchive

/-! # Constructing child records and computing both sizes from the scan -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Arg Segment Layout)
open Slots (Words width BankAt GraphAt Space WritesIn Keep stride)
open LinkFlow (Keeps)
open Indexed (Mask Division)
open Induce (childKey Mem)

variable {V : Type} [Fintype V] {key : V → ℕ} {d : Indexed.Data V}
  {A : Mask V} {p : Division V} {q w j s t i f k : ℕ} {y z : Data 48}

def childArgs (b : Fin 48) (r : ℕ) : List (Arg 48) := [
  .const 0 0,.const 1 1,.copy 2 35,.bin .add 3 28 28,.bin .add 3 2 3,
  .bin .add 4 29 29,.bin .add 4 3 4,.copy 5 b,.const 6 0,.const 7 0,
  .const 8 0,.const 9 0,.const 10 0,.const 11 r,.bin .mul 11 11 27,
  .bin .add 11 30 11,.const 12 0]

def countArgs (b : Fin 48) : List (Arg 48) := [
  .const 0 2,.bin .sub 24 7 b,.bin .div 24 24 0,
  .bin .sub 25 22 7,.bin .div 25 25 0]

def restrict (b : Fin 48) (r : ℕ) :=
   (Link.call (Layout.low (by decide : 12+2 ≤ 48)) (childArgs b r) Induce.program 0 22).seq
      (Segment.assignments (countArgs b))

theorem restrict_good (b : Fin 48) (r : ℕ) : (restrict b r).Good :=
  (Link.call_good _ _ Induce.fixed.2 _ _).seq (Segment.assignments_good _)

theorem smallChild (hv : d.vol ≤ q) (A : Mask V) : (d.induce A).val.vol ≤ q := by
  obtain ⟨h,l⟩ := RegionTest.sizes d A
  unfold Indexed.Data.vol at *
  omega

set_option maxHeartbeats 1600000 in
theorem restrict_run (b : Fin 48) (r : ℕ) (bhi : 26 ≤ b.val)
    (hb : y.regs b = t) (hr : r ≤ 1) (lo : j+10*q ≤ t) (hi : t ≤ j+12*q)
    (h : Frame y d q j f k p) (hs : Space w q j) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hw : Words w y.mem)
    (a : BankAt y.mem key A (j+r*q)) (g : GraphAt y.mem key d (j+8*q)) :
    let c := (d.induce A).val
    ∃ z u, (restrict b r).RunsTo w y z u ∧ u ≤ 24+32*d.vol ∧
      Moved w y z t (t+2*q) ∧ GraphAt z.mem (childKey key A) c t ∧
      z.regs 24 = c.vs.length ∧ z.regs 25 = c.es.length := by
  intro c
  have room := hs.room
  unfold stride at room
  have hq := hs.pos
  have small := hv
  unfold Indexed.Data.vol at small
  have le : r*q ≤ q := by simpa using Nat.mul_le_mul_right q hr
  have len := Slots.length_le key d
  have mark : Induce.Marks y.mem key A (j+r*q) (j+8*q) :=
    ⟨fun v => by have := hn.lt v; omega,a⟩
  obtain ⟨N,x⟩ := Induce.produce (j := t) d mark g (by omega) (room.of_le (by omega))
  let L := Layout.low (by decide : 12+2 ≤ 48)
  let input := (Induce.entry y.mem d (j+8*q) t (j+r*q)).data
  have hx : input.Bounded w :=
    Induce.bounded hw (by omega) (by omega) (room.of_le (by omega)) hs.one (.refl _)
  have ok : Arg.Safe w y (childArgs b r) := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,childArgs,Function.update,
      h.volume,h.n,h.m,h.start,h.parent]
    unfold Fits at *; omega
  have view : Link.View L w 0 input (Arg.eval y (childArgs b r)) := by
    refine ⟨?_,rfl,fun i _ => by rw [Arg.mem,Nat.zero_add]; rfl⟩
    intro i
    fin_cases i <;> first | rfl | simp (disch := omega) [input,Induce.entry,Induce.Bank.data,
      L,Layout.low,Arg.eval,Arg.assign,Arg.value,Arg.dest,childArgs,Function.update_of_ne,
      h.volume,h.start,h.parent,h.n,h.m,hb,two_mul]
  obtain ⟨e,u,run,time,mem,mid,last⟩ := x.trace
  have stop : step w Induce.program ⟨21,e.data⟩ = .halt e.j :=
    step_halt (s := ⟨21,e.data⟩) (i := 5) rfl
  obtain ⟨v,go,post⟩ := Link.invoke (s := ⟨0,input⟩) (by simp : 0+2^w ≤ 2^w)
    Induce.fixed.2.2 ok hx view run stop 22
  have eq : v.mem = N := (post.native (s := ⟨0,input⟩) rfl hx run).trans mem
  clear mem
  subst N
  have fr : Keeps y v := by
    intro i hi
    apply post.away i (by omega)
    · exact fun e => by have he := congrArg Fin.val e; simp only [L,Layout.low] at he; omega
    · exact fun r e => by have he := congrArg Fin.val e; simp only [L,Layout.low] at he; omega
    have small : ∀ a ∈ childArgs b r, a.dest.val < 26 := by simp [childArgs,Arg.dest]
    exact fun a h e => by have := small a h; omega
  have ptr : v.regs 7 = t+2*c.vs.length := by
    rw [Induce.length_vertices] at mid
    obtain ⟨m,hv,_,_,rfl⟩ := post.data
    exact (hv.regs 7).trans mid
  have endpos : v.regs 22 = t+2*c.vs.length+2*c.es.length := by
    rw [post.reg,last,Induce.result,Induce.length_pack,Nat.add_assoc]
  have vc : c.vs.length+c.es.length+1 ≤ q := smallChild hv A
  have start := (fr b bhi).trans hb
  have ok' : Arg.Safe w v (countArgs b) := by
    simp (disch := omega) [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,countArgs,
      Function.update_of_ne,start,ptr,endpos]
    unfold Fits at *; omega
  have same : Keeps v (Arg.eval v (countArgs b)) :=
    fun i h => Arg.away _ _ _ (by simp [countArgs,Arg.dest]; omega)
  have names : Keys.Names (childKey key A) q :=
    ⟨Induce.injective hn.inj _,fun v => hn.lt v.val⟩
  have words : Words w v.mem := Slots.pack_fits hw x.written
    (fun v hv => hs.small.of_le (Slots.small names.lt c v hv).le)
  have bound := Induce.result_le key d A
  refine ⟨_,_,go.seq (Segment.assign ok'),?_,⟨fr.trans same,words,
    fun i hi => x.written.away _ (by omega)⟩,x.written.held,?_,?_⟩
  · rw [Link.ticks,show (childArgs b r).length = 17 from rfl,show (countArgs b).length = 5 from rfl]
    omega
  all_goals simp (disch := omega) [Arg.eval,Arg.assign,Arg.value,Arg.dest,countArgs,
    Function.update_of_ne,start,ptr,endpos]

end DFVS.Flat.RecRAM
