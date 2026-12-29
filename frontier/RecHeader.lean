import RecChild

/-! # Entering and leaving a recursive frame

The seven header words record the parent budget and sizes, child budget,
return stage, and two vertex counts. Neither counts nor masks are passed
across an unbounded computation by a register preservation hypothesis.
-/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (Words width BankAt GraphAt Space WritesIn Keep stride)
open LinkFlow (Keeps)
open Indexed (Division)
open Induce (Mem)

variable {V U : Type} {d : Indexed.Data V} {c : Indexed.Data U} {p : Division V}
  {q w j f k a b e : ℕ} {y z : Data 48} {M N : Mem}

def Header (q j : ℕ) (d : Indexed.Data V) (k : ℕ) (p : Division V) (e a b : ℕ)
    (M : Mem) := Block.HoldsList (j+4*q) [k,d.vs.length,d.es.length,p.budget,e,a,b] M

theorem Header.frame (h : Header q j d k p e a b M) (ht : 2 ≤ q)
    (fr : Keep M N (j+4*q) (j+8*q)) : Header q j d k p e a b N :=
  Block.HoldsList.frame h (fun v lo hi => fr _ lo (by simp at hi; omega))

def metaArgs : List (Arg 48) := [.copy 46 24,.copy 47 25,.const 0 4,.bin .mul 0 0 27,.bin .add 0 30 0,.const 1 1]

def metaRegs : List (Fin 48) := [26,28,29,40,42,38,46]

def downArgs : List (Arg 48) := [
  .copy 26 40,.copy 28 46,.copy 29 47,.const 1 1,
  .const 0 14,.bin .mul 0 0 27,.bin .add 30 30 0,.bin .sub 31 31 1]

def down :=
  ((Segment.assignments metaArgs).seq (spill metaRegs)).seq (Segment.assignments downArgs)

theorem down_good : down.Good :=
  ((Segment.assignments_good _).seq (spill_good _)).seq (Segment.assignments_good _)

set_option maxHeartbeats 750000 in
theorem descend (s : Frame y d q j f k p) (hs : Space w q j) (ht : 2 ≤ q)
    (hw : Words w y.mem) (hv : d.vol ≤ q) (hc : c.vol ≤ q)
    (fit : Fits w f) (hk : k ≤ q) (hp : p.budget ≤ q) (he : e ≤ 2) (ha : a ≤ q)
    (flag : y.regs 42 = e) (prior : y.regs 38 = a)
    (cn : y.regs 24 = c.vs.length) (cm : y.regs 25 = c.es.length) :
    ∃ z, down.RunsTo w y z 28 ∧ Local z c q (j+stride q) (f-1) p.budget ∧
      Header q j d k p e a c.vs.length z.mem ∧
      WritesIn y.mem z.mem (j+4*q) (j+8*q) ∧ Words w z.mem := by
  have hi := hs.room
  unfold stride at hi
  have ok : Arg.Safe w y metaArgs := by
    simp [metaArgs,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,s.volume,s.start]
    unfold Fits at *; omega
  let u := Arg.eval y metaArgs
  have h0 : u.regs 0 = j+4*q := by
    simp [u,metaArgs,Arg.eval,Arg.value,Arg.assign,Arg.dest,Function.update,s.start,s.volume]
  have vals : metaRegs.map u.regs = [k,d.vs.length,d.es.length,p.budget,e,a,c.vs.length] :=
    by simp [u,metaRegs,metaArgs,Arg.eval,Arg.value,Arg.assign,Arg.dest,Function.update,
      s.budget,s.child,s.n,s.m,flag,prior,cn]
  obtain ⟨v,run,m,held⟩ := save metaRegs _ (by simp [metaRegs]) vals h0 rfl
    (hi.of_le (by simp [metaRegs]; omega)) hw (by
      unfold Indexed.Data.vol at hc hv
      simp only [List.mem_cons,List.not_mem_nil]
      intro i h
      apply hi.of_le
      rcases h with h | h | h | h | h | h | h | h <;> first | contradiction | omega)
  have vol : v.regs 27 = q := (m.same _ (by decide)).trans s.volume
  have st : v.regs 30 = j := (m.same _ (by decide)).trans s.start
  have fuel : v.regs 31 = f := (m.same _ (by decide)).trans s.fuel
  have ok' : Arg.Safe w v downArgs := by
    simp [downArgs,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,vol,st,fuel]
    unfold Fits at *
    omega
  refine ⟨_,((Segment.assign ok).seq run).seq (Segment.assign ok'),
    ⟨⟨vol,?_,?_,(m.same _ (by decide)).trans s.bits,(m.same _ (by decide)).trans s.high⟩,
    (m.same 40 (by decide)).trans s.child,(m.same 46 (by decide)).trans cn,
    (m.same 47 (by decide)).trans cm⟩,held,m.frame.widen le_rfl (by simp [metaRegs]; omega),m.words⟩
  all_goals simp [downArgs,Arg.eval,Arg.value,Arg.assign,Arg.dest,Function.update,vol,st,fuel,stride]

def popArgs : List (Arg 48) := [
  .const 0 14,.bin .mul 0 0 27,.bin .sub 30 30 0,.const 1 1,.bin .add 31 31 1,
  .const 0 4,.bin .mul 0 0 27,.bin .add 0 30 0,
  .load 26 0,.bin .add 0 0 1,.load 28 0,.bin .add 0 0 1,.load 29 0,.bin .add 0 0 1,
  .load 40 0,.bin .add 0 0 1,.load 42 0,.bin .add 0 0 1,.load 38 0,.bin .add 0 0 1,.load 39 0]

def pop := (Segment.assignments popArgs).seq (Segment.assignments initArgs)

theorem pop_good : pop.Good := (Segment.assignments_good _).seq (Segment.assignments_good _)

set_option maxHeartbeats 1300000 in
theorem ascend (s : Control y q (j+stride q) (f-1))
    (hs : Space w q j) (ht : 2 ≤ q) (hf : 0 < f) (fit : Fits w f)
    (h : Header q j d k p e a b y.mem) :
    ∃ z, pop.RunsTo w y z 31 ∧ Frame z d q j f k p ∧ z.mem = y.mem ∧
      z.regs 41 = y.regs 41 ∧ z.regs 42 = e ∧ z.regs 38 = a ∧ z.regs 39 = b ∧ z.regs 1 = 1 := by
  have hi := hs.room
  unfold stride at hi
  have ok : Arg.Safe w y popArgs := by
    simp [popArgs,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,s.volume,
      s.start,s.fuel,stride]
    unfold Fits at *; omega
  let u := Arg.eval y popArgs
  have start : u.regs 30 = j := by
    simp [u,popArgs,Arg.eval,Arg.value,Arg.assign,Arg.dest,Function.update,s.start,s.volume,stride]
  have fuel : u.regs 31 = f := by
    simp [u,popArgs,Arg.eval,Arg.value,Arg.assign,Arg.dest,Function.update,s.fuel]; omega
  simp only [Header,Block.holdsList_cons_iff] at h
  obtain ⟨k₀,n₀,m₀,b₀,e₀,a₀,c₀,_⟩ := h
  have loaded : u.regs 26 = k ∧ u.regs 28 = d.vs.length ∧ u.regs 29 = d.es.length ∧
      u.regs 40 = p.budget ∧ u.regs 42 = e ∧ u.regs 38 = a ∧ u.regs 39 = b := by
    simp [u,popArgs,Arg.eval,Arg.value,Arg.assign,Arg.dest,Function.update,s.start,s.volume,
      stride,k₀,n₀,m₀,b₀,e₀,a₀,c₀]
  obtain ⟨l,n,m,c,x,r,t⟩ := loaded
  have loc : Local u d q j f k := ⟨⟨s.volume,start,fuel,s.bits,s.high⟩,l,n,m⟩
  obtain ⟨run,g⟩ := initiate loc c hs
  exact ⟨_,(Segment.assign ok).seq run,g,rfl,rfl,x,r,t,rfl⟩

end DFVS.Flat.RecRAM
