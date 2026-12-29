import BackUnwind

/-! # Resetting both pointers for a new trial -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Segment At)
open Relocate (Code)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
open Restoration (other flag Frames bank unwind trials)
variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
    {q k h len i j pc t n K : ℕ} {key : V → ℕ} {v : V} {x y z : Data R}
    {M N T A : Mem} {X : Mask V} {Q : Code R} {F : Frames V}

def rewind : List (Arg R) := [
  .bin .add 55 62 53,.bin .mul 56 48 48,.const 0 43,.bin .mul 56 0 56,
  .bin .mul 0 53 59,.bin .add 56 56 0,.const 57 0,.copy 58 48,.const 47 1]

def pass := (Segment.assignments rewind).seq reverse

theorem pass_good : pass.Good := (Segment.assignments_good _).seq reverse_good

set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
omit [Fintype V] [DecidableEq V] in
theorem rewind_ok (c : Info x q k n len) (hq : 0 < q) (hl : len ≤ q)
    (u : x.regs 54 = j) :
    ∃ y, (Segment.assignments rewind).RunsTo (width q+1) x y 9 ∧
      Cursor y q k n len j len 0 ∧ y.mem = x.mem ∧ y.regs 47 = 1 ∧
      y.regs 51 = x.regs 51 := by
  obtain ⟨hs,hb⟩ := Ascent.room hq hl
  have ha := hs.mono (Nat.le_succ _)
  have he := hb.mono (Nat.le_succ _)
  have sq : 0 < q*q := Nat.mul_pos hq hq
  unfold Ascent.slot Restoration.base at ha
  have ok : Arg.Safe (width q+1) x rewind := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,rewind,Function.update,
      c.start,c.size,c.stride,c.cap]
    repeat' first | constructor | exact ha.of_le (by omega) | exact he.of_le (by omega)
  refine ⟨_,Segment.assign ok,⟨c.change ?_,u,?_,?_,rfl,?_⟩,rfl,rfl,rfl⟩
  · intro r hr
    apply Arg.away
    intro a m
    have hm : ∀ a ∈ rewind, a.dest.val < 48 ∨ 54 ≤ a.dest.val ∧ a.dest.val ≤ 58 := by decide
    have := hm a m
    omega
  · simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,rewind,Function.update,c.start,c.size]
  · simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,rewind,Function.update,
      c.stride,c.cap,c.size,Ascent.slot,Restoration.base]
  · simp [Arg.eval,Arg.value,Arg.assign,Arg.dest,rewind,Function.update,c.cap,
      Restoration.other,Ne.symm hq.ne']

def passSite (pc : ℕ) := startAt (pc+9)

set_option maxRecDepth 8000 in
theorem ascend (p : At Q pc (pass.code pc)) (hn : Keys.Names key q) (hq : 0 < q)
    (b : 2*j+1 ≤ K) (a : Restoration.Ascent q key j 0 F M N t)
    (c : Info x q k n F.length) (u : x.regs 54 = j)
    (hl : F.length ≤ q) (uf : Uniform n F) (globalK : x.regs 51 = K)
    (mem : x.mem = pair (width q) M A) (ha : Words (width q) A) :
    ∃ z B m, Trace key q Q (passSite pc) K ⟨pc,x⟩ ⟨pc+pass.size,z⟩ m ∧
      z.mem = pair (width q) N B ∧ Words (width q) B ∧
      Result q k n F.length j 0 (Restoration.bank q F) K (unwind j F).1 z ∧
      m ≤ 12*t+10 := by
  obtain ⟨fst,snd⟩ := Segment.split p
  obtain ⟨y,r,c₁,e,f₁,u₁⟩ := rewind_ok c hq hl u
  have l := loop snd
  have it := unwindLoop l hn hq b a (by rw [Nat.zero_add]; exact c₁) (by simpa)
    uf (e.trans mem) ha f₁ (u₁.trans globalK) (k:=k) (len:=F.length)
  obtain ⟨z,B,m,go,em,w,res,le⟩ := it
  change At Q (pc+9) _ at snd
  have ee : pc+pass.size = done (pc+9) := by
    rw [done_eq]
    change pc+(9+reverse.size) = _
    rw [← Nat.add_assoc]
  rw [ee]
  by_cases h : (unwind j F).1.isSome = true
  · rw [resumed,if_pos h] at go
    have stop := exit l (res.cursor h) (width q+1)
    exact ⟨_,_,_,.seq (.code (r fst)) (.seq go (.code stop)),em,w,res,by omega⟩
  rw [resumed,if_neg h] at go
  exact ⟨_,_,_,.seq (.code (r fst)) go,em,w,res,by omega⟩

end DFVS.Flat.Back
