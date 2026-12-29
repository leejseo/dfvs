import RecSpawn

/-! # Calling the split code without losing the stack pointer or fuel -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (Words width BankAt GraphAt Space WritesIn Keep stride)
open LinkFlow (Keeps)
open Indexed (Division)
open Induce (Mem)

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {p : Division V}
  {q j f k i : ℕ} {y z : Data 48}

def protectArgs : List (Arg 48) := [.const 0 12,.bin .mul 0 0 27,.const 1 1]
def protect := (Segment.assignments protectArgs).seq (spill [30,31])

def splitArgs : List (Arg 48) := [
  .copy 18 26,.copy 19 27,.const 20 8,.bin .mul 20 20 27,.bin .add 21 28 28,
  .bin .add 23 20 21,.bin .add 22 29 29,.bin .add 22 23 22,.copy 24 32,.copy 25 33]

def recoverArgs : List (Arg 48) := [
  .const 0 2,.bin .div 28 29 0,.bin .sub 29 30 31,.bin .div 29 29 0,
  .const 0 12,.bin .mul 0 0 27,.load 30 0,.const 1 1,.bin .add 0 0 1,.load 31 0,
  .const 42 0,.const 38 0]

def plan := ((protect.seq (Segment.assignments splitArgs)).seq LinkSeparator.separator).seq
  (Segment.assignments recoverArgs)

theorem plan_good : plan.Good :=
  ((((Segment.assignments_good _).seq (spill_good _)).seq (Segment.assignments_good _)).seq
    LinkSeparator.good).seq (Segment.assignments_good _)

theorem protect_run (s : Entry q j f k key d y) (hs : Space (width q) q j)
    (hf : Fits (width q) f) (hv : d.vol ≤ q) :
    ∃ z, protect.RunsTo (width q) y z 7 ∧ Entry q j f k key d z ∧
      Block.HoldsList (12*q) [j,f] z.mem ∧ Keep y.mem z.mem (stride q) j := by
  have hi := hs.room
  have hq := hs.pos
  unfold stride at hi
  have ok : Arg.Safe (width q) y protectArgs := by
    simp [protectArgs,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,s.volume]
    unfold Fits at *; omega
  let u := Arg.eval y protectArgs
  have h0 : u.regs 0 = 12*q := by
    simp [u,protectArgs,Arg.eval,Arg.value,Arg.assign,Arg.dest,Function.update,s.volume]
  have fr : Keeps y u := fun i hi => Arg.away _ _ _ (by simp [protectArgs,Arg.dest]; omega)
  have vals : [30,31].map u.regs = [j,f] := by
    simp [u,protectArgs,Arg.eval,Arg.assign,Arg.value,Arg.dest,Function.update,s.start,s.fuel]
  obtain ⟨z,run,m,out⟩ := save [30,31] [j,f] (by simp) vals h0 rfl (hi.of_le (by simp; omega))
    s.words (by simp [hi.of_le (show j ≤ _ by omega),hf])
  exact ⟨z,(Segment.assign ok).seq run,⟨s.toLocal.frame (fr.trans m.same),
    graphFrame s.graph (m.frame.keep (.inl (by omega))) hv,m.words⟩,
    out,m.frame.keep (.inr (by simp [stride]; omega))⟩

theorem arrange (s : Local y d q j f k) (hs : Space (width q) q j) (hv : d.vol ≤ q) :
    (Segment.assignments splitArgs).RunsTo (width q) y (Arg.eval y splitArgs) 10 ∧
      LinkPivot.Params (Arg.eval y splitArgs) d q k := by
  have hi := hs.enough
  have := hs.pos
  unfold stride at hi
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q) y splitArgs := by
    simp [splitArgs,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,s.volume,s.n,s.m]
    unfold Fits at *; omega
  refine ⟨Segment.assign ok,s.budget,s.volume,?_,?_,?_,?_,s.bits,s.high⟩
  all_goals simp [splitArgs,Arg.eval,Arg.value,Arg.assign,Arg.dest,Function.update,s.volume,s.n,s.m,two_mul]

theorem recover (s : LinkBanks.Loc y d q k i)
    (h : Block.HoldsList (12*q) [j,f] y.mem) (hs : Space (width q) q j) (hv : d.vol ≤ q) :
    (Segment.assignments recoverArgs).RunsTo (width q) y (Arg.eval y recoverArgs) 12 ∧
      Local (Arg.eval y recoverArgs) d q j f k := by
  have hi := hs.enough
  have := hs.pos
  unfold stride at hi
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q) y recoverArgs := by
    simp [recoverArgs,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,
      s.volume,s.size,s.arcpos,s.endpos]
    unfold Fits at *; omega
  simp only [Block.holdsList_cons_iff] at h
  refine ⟨Segment.assign ok,⟨s.volume,?_,?_,s.exponent,s.ctrl⟩,s.budget,?_,?_⟩
  all_goals simp [recoverArgs,Arg.eval,Arg.value,Arg.assign,Arg.dest,Function.update,
    s.volume,s.size,s.arcpos,s.endpos,h.1,h.2.1]

structure Planned (y : Data 48) (q j f k : ℕ) (key : V → ℕ) (d : Indexed.Data V)
    (o : Option (Division V)) : Prop extends Local y d q j f k where
  words : Words (width q) y.mem
  flag : y.regs 41 = o.isSome.toNat
  budget' : y.regs 40 = (o.map Division.budget).getD 0
  stage : y.regs 42 = 0
  prior : y.regs 38 = 0
  ready : ∀ p, o = some p → Store.Parent y.mem q key d p

variable [Fintype V] [DecidableEq V]

theorem plan_run (s : Entry q j f k key d y) (hs : Space (width q) q j)
    (hf : Fits (width q) f) (lim : j ≤ 42*(q*q))
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q) :
    ∃ z t, plan.RunsTo (width q) y z t ∧ t ≤ 29+240*(d.split k).time ∧
      Keep y.mem z.mem (stride q) j ∧ Planned z q j f k key d (d.split k).val := by
  obtain ⟨u,r₁,hu,header,kept⟩ := protect_run s hs hf hv
  obtain ⟨r₂,params⟩ := arrange hu.toLocal hs hv
  obtain ⟨v,t,r₃,le,res⟩ := LinkSeparator.execute params hd hn hv hk hu.words hu.graph
  obtain ⟨i,c⟩ := res.out
  have low := Pivot.low hs.pos
  have hold := header.frame (mem' := v.mem) (fun z l r => res.keep z l (by
    simp at r
    have := hs.pos
    omega))
  obtain ⟨r₄,loc⟩ := recover c.toLoc hold hs hv
  refine ⟨_,_,((r₁.seq r₂).seq r₃).seq r₄,by omega,
    kept.trans (res.keep.sub (by unfold stride; omega) (by unfold Pivot.base; omega)),
    loc,c.words,res.flag,res.budget,rfl,rfl,res.ready⟩

end DFVS.Flat.RecRAM
