import Guesses

/-!
# Keeping the first successful answer during intersection guesses

A three-register program decides whether to visit the guard. Register 1
holds the persistent flag. At the unique call port the continuation of
the guard supplies its success bit in register 2. The payload stays in
the indexed interface. Counter traces and controller traces share their
memory at every visit.
-/
namespace DFVS.Flat.Accumulator
open Cslib.WordRAM
open Induce (Mem)
open Indexed (Mask oracleFree)
open Slots (BankAt WritesIn Words width)
open SubsetLoop (atPC)

variable {V : Type} {M N : Mem} {w q g j z t h k l n : ℕ}
  {key : V → ℕ} {d : Indexed.Data V} {W I : Mask V}
  {a b : Option (Mask V)} {xs : List (Mask V)} {s u : State 7}

def flag (a : Option (Mask V)) := a.isSome.toNat

/-- Stop at PC 2 only when the old flag is zero. On return, copy the
result bit into the persistent register. The other exit skips the call. -/
def program : Program .standard 3 := [
  .branch (.eq 1 0) 2, .halt 1, .op (.copy 1 2), .halt 1]

theorem fixed : program.length = 4 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]

def regs (M : Mem) (old answer : ℕ) : Data 3 := ⟨![0,old,answer],M⟩

def start (M : Mem) (f : ℕ) : State 3 := ⟨0,regs M f f⟩

theorem bounded {i r : ℕ} (hw : Words (width q) M) (hi : i ≤ 1) (hr : r ≤ 1) :
    (regs M i r).Bounded (width q) := by
  have ho : Fits (width q) 1 := fits_one (by unfold width; omega)
  refine ⟨?_,hw⟩
  intro a
  fin_cases a
  · exact fits_zero _
  · exact ho.of_le hi
  · exact ho.of_le hr

theorem skip (w : ℕ) (M : Mem) :
    Runs w program (start M 1) ⟨1,regs M 1 1⟩ 1 ∧
    step w program ⟨1,regs M 1 1⟩ = .halt 1 := by
  refine ⟨.single ?_,step_halt (s := ⟨1,regs M 1 1⟩) (i := 1) rfl⟩
  unfold Next
  rw [step_branch (c := .eq 1 0) (t := 2) (by rfl),
    if_neg (show ¬(Cond.eq 1 0).Holds (start M 1).data from Nat.one_ne_zero)]
  rfl

theorem request (w : ℕ) (M : Mem) :
    Runs w program (start M 0) ⟨2,regs M 0 0⟩ 1 := by
  refine .single ?_
  unfold Next
  rw [step_branch (c := .eq 1 0) (t := 2) (by rfl),if_pos (by rfl)]
  rfl

theorem accept (w : ℕ) (M : Mem) (r : ℕ) :
    Runs w program ⟨2,regs M 0 r⟩ ⟨3,regs M r r⟩ 1 ∧
    step w program ⟨3,regs M r r⟩ = .halt r := by
  refine ⟨.single ?_,step_halt (s := ⟨3,regs M r r⟩) (i := 1) rfl⟩
  refine step_op (s := ⟨2,regs M 0 r⟩) (o := .copy 1 2) rfl ?_
  rw [Op.eval_copy]
  apply congrArg some
  apply Data.ext
  · funext i; fin_cases i <;> rfl
  · rfl

variable [DecidableEq V] [Fintype V]

/-- Each presentation is allowed three controller instructions.
An already accepted insertion needs no subset enumeration. -/
def charge (d : Indexed.Data V) (W : Mask V) (j z : ℕ) :=
  Guesses.charge d W j z + if z = 1 then 0 else 3*(d.seq W).length

theorem charge_le (hd : d.Valid) (W : Mask V) (j z : ℕ) :
    charge d W j z ≤ 40*(Reinsert.resume oracleFree d W j z).time := by
  rw [charge,Guesses.charge,Reinsert.resume]
  split
  · simp
  · let f := d.saveFirst oracleFree W j
    have ha := (SubsetLoop.accumulate hd W f none).2
    have hf := Guesses.bill_le hd W j none (d.seq W)
    have hp := SubsetLoop.body_pos f none (d.seq W)
    have hb := SubsetLoop.body_le hd f none (d.vs.filter W) Indexed.zero
    have hl := List.length_filter_le W d.vs
    simp only [f,Indexed.Data.compressKnown,Indexed.Data.seq,Indexed.Data.subsets,
      Reinsert.listTime,Indexed.Code.time_bind,Indexed.Data.val_list,Indexed.Data.time_list] at ha hf hp hb ⊢
    omega

/-- A visit's branch depends on the word register, with no inspection
of the indexed answer. Arguments after the payloads are the incoming
and outgoing flag, controller time and cost at the call port. -/
inductive Visit (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V)
    (g j : ℕ) (I : Mask V) : Mem → Mem → Option (Mask V) → Option (Mask V) →
      ℕ → ℕ → ℕ → ℕ → Prop where
  | skip {M : Mem} {a : Option (Mask V)}
      (go : Runs (width q) program (start M 1) ⟨1,regs M 1 1⟩ 1)
      (halt : step (width q) program ⟨1,regs M 1 1⟩ = .halt 1) :
      Visit q key d W g j I M M a a 1 1 2 0
  | test {M N : Mem} {a : Option (Mask V)} {t answer : ℕ} {x : GuessGuard.Bank}
      (go : Runs (width q) program (start M 0) ⟨2,regs M 0 0⟩ 1)
      (hd : d.Valid) (guard : GuessGuard.Prepared q M N key d W g j I)
      (scan : GuessGuard.Run (width q) 0 (GuessGuard.entry M d q g j) 14 x (14*d.vs.length+1))
      (mem : x.mem = N) (count : x.count = (Indexed.read I).card)
      (run : Cslib.WordRAM.run (width q) GuessGuard.program (GuessGuard.ram d)
        ⟨0,(GuessGuard.entry M d q g j).data⟩ = some (answer,t))
      (ret : Option (Mask V)) (c : ℕ) (bit : ℕ)
      (reply : let y := GuessGuard.resume d I (GuessGuard.stored N q key) j x.count answer
               ret = y.val ∧ c = y.time ∧ bit = flag ret)
      (copy : Runs (width q) program ⟨2,regs N 0 bit⟩ ⟨3,regs N bit bit⟩ 1)
      (halt : step (width q) program ⟨3,regs N bit bit⟩ = .halt bit) :
      Visit q key d W g j I M N a ret 0 bit 3 (t+c)


private theorem liftCall (hc : Guesses.Call q key d W g j M N a I) :
    let b := (d.saveFirst oracleFree W j a I).val
    ∃ t n, Visit q key d W g j I M N a b (flag a) (flag b) t n := by
  cases a with
  | some Y =>
    change N = M at hc
    subst N
    exact ⟨2,0,.skip (skip _ _).1 (skip _ _).2⟩
  | none =>
    change d.Valid ∧ GuessGuard.Prepared q M N key d W g j I at hc
    obtain ⟨t,answer,x,run,go,hmem,c,_,_,eq,_,_⟩ := hc.2.tryGuess hc.1
    let a := GuessGuard.resume d I (GuessGuard.stored N q key) j x.count answer
    let b := (d.tryGuess oracleFree W j I).val
    exact ⟨3,t+a.time,.test (request _ _) hc.1 hc.2 go hmem c run
      b a.time (flag b) ⟨eq,rfl,rfl⟩ (accept _ _ _).1 (accept _ _ _).2⟩

theorem Visit.correct (r : Visit q key d W g j I M N a b h k t n) (ha : h = flag a) :
    Guesses.Call q key d W g j M N a I ∧ b = (d.saveFirst oracleFree W j a I).val ∧
    k = flag b ∧ 2 ≤ t ∧ t ≤ 3 ∧ n ≤ Guesses.fee d W j a I := by
  cases r with
  | skip =>
    cases a with
    | none => contradiction
    | some x => exact ⟨rfl,rfl,rfl,le_rfl,by decide,Nat.zero_le _⟩
  | test go hd guard scan mem count run ret c bit reply copy halt =>
    cases a with
    | some X => contradiction
    | none =>
      obtain ⟨s',v',x',run',_,_,count',_,_,eq,le,_⟩ := guard.tryGuess hd
      have e := Option.some.inj (run'.symm.trans run)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨val,time,flagEq⟩ := reply
      rw [count'.trans count.symm] at eq le
      rw [time]
      exact ⟨⟨hd,guard⟩,val.trans eq.symm,flagEq,by decide,le_rfl,le⟩


/-- The accumulator value and its hardware flag are separate indices.
The last three indices count counter steps, controller steps including
each halt, and the work of guards with their indexed continuations. -/
inductive Trace (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) (g j : ℕ) :
    State 7 → State 7 → Option (Mask V) → Option (Mask V) → ℕ → ℕ →
    List (Mask V) → ℕ → ℕ → ℕ → Prop where
  | visit {M N : Mem} {e i c r : ℕ} {I : Mask V} {a b : Option (Mask V)} {h k t n : ℕ}
      (read : BankAt M key I 0) (call : Visit q key d W g j I M N a b h k t n)
      (reset : Next (width q) SubsetLoop.program (atPC 0 N (4*q) e i c r) (atPC 1 N (4*q) e e c r)) :
      Trace q key d W g j (atPC 0 M (4*q) e i c r) (atPC 1 N (4*q) e e c r)
        a b h k [I] 1 t n
  | raise {M : Mem} {e i c r u h : ℕ} {a : Option (Mask V)}
      (run : Runs (width q) SubsetLoop.program (atPC 1 M (4*q) e (i+1) c r)
        (atPC 0 (Function.update M u 1) (4*q) e i u 0) 7) :
      Trace q key d W g j (atPC 1 M (4*q) e (i+1) c r)
        (atPC 0 (Function.update M u 1) (4*q) e i u 0) a a h h [] 7 0 0
  | lower {M : Mem} {e i c r u h : ℕ} {a : Option (Mask V)}
      (run : Runs (width q) SubsetLoop.program (atPC 1 M (4*q) e (i+1) c r)
        (atPC 1 (Function.update M u 0) (4*q) e i u 1) 7) :
      Trace q key d W g j (atPC 1 M (4*q) e (i+1) c r)
        (atPC 1 (Function.update M u 0) (4*q) e i u 1) a a h h [] 7 0 0
  | seq {s u v : State 7} {a b c : Option (Mask V)} {xs ys : List (Mask V)}
      {h k r l m t p n o : ℕ}
      (left : Trace q key d W g j s u a b h k xs l t n)
      (right : Trace q key d W g j u v b c k r ys m p o) :
      Trace q key d W g j s v a c h r (xs++ys) (l+m) (t+p) (n+o)

/-- Once the saved bit is set, every remaining transition of the
counter already runs on its own original memory. No guard is called. -/
theorem Trace.bypass (r : Trace q key d W g j s u a b h k xs l t n) (ha : h = 1) :
    b = a ∧ k = 1 ∧ t = 2*xs.length ∧ n = 0 ∧ Runs (width q) SubsetLoop.program s u l := by
  induction r with
  | visit _ call reset =>
    cases call with
    | skip => exact ⟨rfl,rfl,rfl,rfl,.single reset⟩
    | test => contradiction
  | raise run | lower run => exact ⟨rfl,ha,rfl,rfl,run⟩
  | seq _ _ left right =>
    obtain ⟨rfl,f,l,rfl,a⟩ := left ha
    obtain ⟨rfl,g,r,rfl,b⟩ := right f
    exact ⟨rfl,g,by rw [List.length_append,Nat.mul_add,l,r],rfl,a.trans b⟩

private theorem bill_append (d : Indexed.Data V) (W : Mask V) (j : ℕ) (a : Option (Mask V))
    (xs ys : List (Mask V)) :
    Guesses.bill d W j a (xs++ys) = Guesses.bill d W j a xs +
      Guesses.bill d W j (xs.foldl (fun z y => (d.saveFirst oracleFree W j z y).val) a) ys := by
  induction xs generalizing a with
  | nil => simp [Guesses.bill]
  | cons I xs ih => simp [Guesses.bill,ih,Nat.add_assoc]

theorem Trace.correct (r : Trace q key d W g j s u a b h k xs l t n) (ha : h = flag a) :
    Interleave.Trace q key (d.saveFirst oracleFree W j) (Guesses.Call q key d W g j)
      s u a b xs l ∧
    k = flag b ∧ 2*xs.length ≤ t ∧ t ≤ 3*xs.length ∧ n ≤ Guesses.bill d W j a xs := by
  induction r with
  | visit read call reset =>
    obtain ⟨hc,rfl,hf,lo,hi,fee⟩ := call.correct ha
    exact ⟨.visit read hc reset,hf,lo,hi,by simpa [Guesses.bill] using fee⟩
  | raise run => exact ⟨.raise run,ha,le_rfl,le_rfl,le_rfl⟩
  | lower run => exact ⟨.lower run,ha,le_rfl,le_rfl,le_rfl⟩
  | seq _ _ left right =>
    obtain ⟨rl,f,ll,ul,cl⟩ := left ha
    obtain ⟨rr,g,lr,ur,cr⟩ := right f
    rw [List.length_append,Nat.mul_add,Nat.mul_add,bill_append,← rl.fold]
    exact ⟨rl.seq rr,g,Nat.add_le_add ll lr,Nat.add_le_add ul ur,Nat.add_le_add cl cr⟩

/-- Every counter execution with the original calls lifts without
changing any counter register, any input mask, or the endpoint memories. -/
theorem liftTrace
    (r : Interleave.Trace q key (d.saveFirst oracleFree W j) (Guesses.Call q key d W g j)
      s u a b xs l) :
    ∃ t n, Trace q key d W g j s u a b (flag a) (flag b) xs l t n := by
  induction r with
  | visit read call reset =>
    obtain ⟨t,n,go⟩ := liftCall call
    exact ⟨t,n,.visit read go reset⟩
  | raise run => exact ⟨0,0,.raise run⟩
  | lower run => exact ⟨0,0,.lower run⟩
  | seq _ _ left right =>
    obtain ⟨_,_,l⟩ := left
    obtain ⟨_,_,r⟩ := right
    exact ⟨_,_,l.seq r⟩


/-- The final two instructions of the subset program follow the
interleaved body. The result bit occupies register 1 of the controller. -/
structure Complete (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) (g j : ℕ)
    (M N : Mem) : Prop where
  trace : let r := (d.vs.filter W).length
          ∃ c x t n,
            Trace q key d W g j (SubsetLoop.entry M (4*q) r)
              (atPC 1 N (4*q) (4*q+r) (4*q) c x)
              none (Guesses.first d W j) 0 (flag (Guesses.first d W j))
              (d.seq W) (SubsetLoop.time r) t n ∧
            Next (width q) SubsetLoop.program (atPC 1 N (4*q) (4*q+r) (4*q) c x)
              (atPC 10 N (4*q) (4*q+r) (4*q) c x) ∧
            step (width q) SubsetLoop.program (atPC 10 N (4*q) (4*q+r) (4*q) c x) = .halt 1

theorem complete_iff :
    Complete q key d W g j M N ↔
    Interleave.Complete q key (d.saveFirst oracleFree W j) (Guesses.Call q key d W g j)
      M N (d.vs.filter W) none := by
  constructor
  · intro h
    obtain ⟨c,x,_,_,go,stop,halt⟩ := h.trace
    exact ⟨c,x,(go.correct rfl).1,stop,halt⟩
  · intro h
    obtain ⟨c,x,go,stop,halt⟩ := h.trace
    obtain ⟨t,n,run⟩ := liftTrace go
    exact ⟨c,x,t,n,run,stop,halt⟩

def Resume (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V)
    (g j z : ℕ) (M N : Mem) : Prop :=
  if z = 1 then N = M else
    ∃ T, GuessInput.Ready q key d W g M T ∧
    SubsetLoop.Enumeration (width q) (4*q) T key (d.vs.filter W) ∧
    Complete q key d W g j T N ∧
    Guesses.first d W j = (Reinsert.resume oracleFree d W j z).val

theorem resume_iff :
    Resume q key d W g j z M N ↔ Guesses.Resume q key d W g j z M N := by
  simp only [Resume,Guesses.Resume,complete_iff]

theorem of_resume (h : Guesses.Resume q key d W g j z M N) :
    Resume q key d W g j z M N := resume_iff.mpr h

theorem Resume.guesses (h : Resume q key d W g j z M N) :
    Guesses.Resume q key d W g j z M N := resume_iff.mp h

theorem execute (hd : d.Valid) (hv : d.vol ≤ q) (hn : Keys.Names key q)
    (hm : Words (width q) M) (hg : Block.HoldsList (8*q) (Induce.vertices key d) M)
    (hz : BankAt M key Indexed.zero 0) (hw : BankAt M key W g)
    (lo : q ≤ g) (hi : g+q ≤ 3*q) (hj : j ≤ q) (z : ℕ) :
    ∃ N, Resume q key d W g j z M N ∧ WritesIn M N (4*q) (6*q) ∧
      Words (width q) N ∧ BankAt N key W g := by
  obtain ⟨N,r,fr,wt,inW⟩ := Guesses.execute hd hv hn hm hg hz hw lo hi hj z
  exact ⟨N,of_resume r,fr,wt,inW⟩

/-- On a compression, the last flag is the success bit of the actual
indexed return value. The charge includes both programs' halts. -/
theorem Resume.measured (h : Resume q key d W g j z M N) (hz : z ≠ 1) :
    let a := (Reinsert.resume oracleFree d W j z).val
    let r := (d.vs.filter W).length
    ∃ T c x t n, GuessInput.Ready q key d W g M T ∧
      Trace q key d W g j (SubsetLoop.entry T (4*q) r)
        (atPC 1 N (4*q) (4*q+r) (4*q) c x)
        none a 0 (flag a) (d.seq W) (SubsetLoop.time r) t n ∧
      run (width q) SubsetLoop.program 2 (atPC 1 N (4*q) (4*q+r) (4*q) c x) = some (1,2) ∧
      Reinsert.listTime d W + SubsetLoop.cost r + t + n ≤ charge d W j z := by
  rw [Resume,if_neg hz] at h
  obtain ⟨T,ready,_,complete,eq⟩ := h
  obtain ⟨c,x,t,n,go,stop,halt⟩ := complete.trace
  obtain ⟨_,_,_,ht,hn⟩ := go.correct rfl
  rw [eq] at go
  refine ⟨T,c,x,t,n,ready,go,(Executes.of_runs (.single stop) (Executes.halt halt)).run_eq,?_⟩
  rw [charge,Guesses.charge,if_neg hz,if_neg hz]
  omega


/-- The first successful indexed reply, in presentation order. Later
successes have no effect on the chosen payload. -/
private theorem fold_first (d : Indexed.Data V) (W : Mask V) (j : ℕ)
    (xs : List (Mask V)) (a : Option (Mask V)) :
    xs.foldl (fun y I => (d.saveFirst oracleFree W j y I).val) a =
      match a with
      | some x => some x
      | none => xs.findSome? (fun I => (d.tryGuess oracleFree W j I).val) := by
  induction xs generalizing a with
  | nil => cases a <;> rfl
  | cons I xs ih =>
    rw [List.foldl_cons,ih]
    cases a with
    | some x => rfl
    | none =>
      simp only [Indexed.Data.saveFirst,List.findSome?]
      cases (d.tryGuess oracleFree W j I).val <;> rfl

theorem Trace.first (r : Trace q key d W g j s u none b 0 k xs l t n) :
    b = xs.findSome? (fun I => (d.tryGuess oracleFree W j I).val) ∧ k = flag b := by
  obtain ⟨go,hf,_⟩ := r.correct rfl
  exact ⟨go.fold.trans (fold_first _ _ _ _ _),hf⟩

theorem Visit.bounded (r : Visit q key d W g j I M N a b h k t n) (hm : Words (width q) M) :
    (start M h).data.Bounded (width q) ∧ (regs N h k).Bounded (width q) ∧
    (regs N k k).Bounded (width q) ∧ k ≤ 1 := by
  cases r with
  | skip =>
    have hs := Accumulator.bounded hm le_rfl le_rfl
    exact ⟨hs,hs,hs,le_rfl⟩
  | test _ _ guard _ _ _ _ ret _ bit reply copy _ =>
    have hb : k ≤ 1 := by
      rw [reply.2.2]
      cases b <;> simp [flag]
    have hs := Accumulator.bounded hm (Nat.zero_le _) (Nat.zero_le _)
    have ht := Accumulator.bounded guard.fits (Nat.zero_le _) hb
    exact ⟨hs,ht,copy.bounded ht,hb⟩

/-- Counter and controller data at the common boundary stay bounded. -/
theorem Trace.bounded (r : Trace q key d W g j s u a b h k xs l t n)
    (hs : s.data.Bounded (width q)) (ha : h ≤ 1) :
    u.data.Bounded (width q) ∧ (regs u.data.mem k k).Bounded (width q) ∧ k ≤ 1 := by
  induction r with
  | visit _ call reset =>
    obtain ⟨_,_,hb,hk⟩ := call.bounded hs.2
    exact ⟨reset.bounded ⟨hs.1,hb.2⟩,hb,hk⟩
  | raise run | lower run =>
    have hu := run.bounded hs
    exact ⟨hu,Accumulator.bounded hu.2 ha ha,ha⟩
  | seq _ _ left right =>
    obtain ⟨hm,_,hf⟩ := left hs ha
    exact right hm hf

end DFVS.Flat.Accumulator
