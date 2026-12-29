import Restoration
import Accumulator

/-!
# A word-RAM controller for the reverse traversal of the restoration archive

The controller carries the key and slot cursors, budget and the two mask
addresses. At PC 3 it calls the insertion routine on the current frame.
The routine changes its working memory and supplies one success bit.
A failed call ends this trial immediately.
-/
namespace DFVS.Flat.Ascent
open Cslib.WordRAM
open Induce (Mem)
open Slots (width Words)
open Restoration (Frames bank other unwind Applied insert)
open Indexed (Mask oracleFree)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {X : Mask V} {v : V}
  {q k h i j w t : ℕ} {M N : Mem} {F : Frames V}

/-- Registers 0,1 hold constants. Registers 2,3 are the key cursor
and its lower limit. Registers 4,5 are the slot cursor and stride.
The reply bit, trial budget, input and output bank bases, and the
sum of the two nonzero bases occupy registers 6 to 10. -/
def program : Program .standard 11 := [
  .branch (.eq 2 3) 7, .op (.bin .sub 2 2 1), .op (.bin .sub 4 4 5),
  -- 3. The call at this position supplies memory and register 6.
  .op (.copy 8 9), .op (.bin .sub 9 10 9), .branch (.eq 6 1) 0,
  .halt 0, .halt 1]

theorem fixed : program.length = 8 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def slot (q i : ℕ) := Restoration.base q + i*Isolate.stride q

def data (M : Mem) (q j k i h z : ℕ) : Data 11 :=
  ⟨![0,1,10*q+i,10*q+k,slot q i,Isolate.stride q,z,j,h,other q h,3*q],M⟩

def pc (p : ℕ) (M : Mem) (q j k i h z : ℕ) : State 11 := ⟨p,data M q j k i h z⟩

def entry (M : Mem) (q j i n : ℕ) := pc 0 M q j i (i+n) 0 1

private theorem eqRegs {x y : Data 11} (h : ∀ r, x.regs r = y.regs r)
    (m : x.mem = y.mem) : x = y :=
  Data.ext (funext h) m

private theorem sub {s t : Data 11} {p : ℕ} (f g h : Fin 11) (z : ℕ)
    (hp : program[p]? = some (.op (.bin .sub f g h)))
    (hz : s.regs g-s.regs h = z) (hf : Fits w z) (ht : s.set f z = t) :
    Next w program ⟨p,s⟩ ⟨p+1,t⟩ := by
  refine step_op (s := ⟨p,s⟩) hp ?_
  rw [Op.eval_bin,show BinOp.sub.eval _ _ = s.regs g-s.regs h from rfl,hz,Data.put_of_fits hf,ht]

theorem room (hq : 0 < q) (hi : i ≤ q) :
    Fits (width q) (slot q i) ∧ Fits (width q) (11*q) := by
  have ht : Fits (width q) (Restoration.base q + (i+1)*Isolate.stride q) :=
    Isolate.room hq hi (by unfold Restoration.base; omega)
  have hb : 11*q ≤ Restoration.base q := by
    have := Nat.le_mul_of_pos_left q hq
    unfold Restoration.base
    omega
  rw [Nat.succ_mul] at ht
  exact ⟨ht.of_le (by unfold slot; omega),ht.of_le (by omega)⟩

theorem initial (hq : 0 < q) (hj : j ≤ q) {n : ℕ} (hl : i+n ≤ q)
    (hm : Words (width q) M) : (entry M q j i n).data.Bounded (width q) := by
  obtain ⟨hs,hb⟩ := room hq hl
  refine ⟨?_,hm⟩
  intro r
  fin_cases r <;> first | exact hs | (apply hb.of_le; simp [entry,pc,data,other,Isolate.stride,Ne.symm hq.ne'] <;> omega)

private theorem back (hq : 0 < q) (hk : k ≤ i) (hi : i+1 ≤ q) (M : Mem) (j h : ℕ) :
    Runs (width q) program (pc 0 M q j k (i+1) h 1) (pc 3 M q j k i h 1) 3 := by
  obtain ⟨hs,hb⟩ := room hq (show i ≤ q by omega)
  let x := data M q j k (i+1) h 1
  let y := x.set 2 (10*q+i)
  have h₀ : Next (width q) program ⟨0,x⟩ ⟨1,x⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 7) rfl,
      if_neg (show ¬(Cond.eq 2 3).Holds x from (show 10*q+(i+1) ≠ 10*q+k by omega))]
  have h₁ : Next (width q) program ⟨1,x⟩ ⟨2,y⟩ :=
    sub 2 2 1 (10*q+i) rfl (show 10*q+(i+1)-1 = 10*q+i by omega) (hb.of_le (by omega)) rfl
  have h₂ : Next (width q) program ⟨2,y⟩ (pc 3 M q j k i h 1) := by
    refine sub 4 4 5 (slot q i) rfl (show slot q (i+1)-Isolate.stride q = slot q i by
      unfold slot; rw [Nat.succ_mul]; omega) hs ?_
    refine eqRegs ?_ rfl
    intro r; fin_cases r <;> rfl
  exact .tail _ _ _ _ (.tail _ _ _ _ (.single h₀) h₁) h₂

private theorem swap (hq : 0 < q) (_hh : h = 0 ∨ h = q ∨ h = 2*q)
    (N : Mem) (j k i : ℕ) (z : Bool) :
    Runs (width q) program (pc 3 N q j k i h z.toNat)
      (pc (if z then 0 else 6) N q j k i (other q h) z.toNat) 3 := by
  let x := data N q j k i h z.toNat
  let y := x.set 8 (other q h)
  let u := data N q j k i (other q h) z.toNat
  have h₀ : Next (width q) program ⟨3,x⟩ ⟨4,y⟩ :=
    step_op (s := ⟨3,x⟩) (o := .copy 8 9) rfl rfl
  have h₁ : Next (width q) program ⟨4,y⟩ ⟨5,u⟩ := by
    have rot : 3*q-other q h = other q (other q h) := by
      unfold other
      split_ifs <;> omega
    refine sub 9 10 9 (other q (other q h)) rfl rot
      ((room hq (Nat.zero_le _)).2.of_le (by unfold other; split_ifs <;> omega)) ?_
    refine eqRegs ?_ rfl
    intro r; fin_cases r <;> rfl
  have h₂ : Next (width q) program ⟨5,u⟩ ⟨if z then 0 else 6,u⟩ := by
    unfold Next
    rw [step_branch (c := .eq 6 1) (t := 0) rfl]
    cases z <;> rfl
  exact .tail _ _ _ _ (.tail _ _ _ _ (.single h₀) h₁) h₂

private theorem stop (M : Mem) (q j k h : ℕ) :
    Next (width q) program (pc 0 M q j k k h 1) (pc 7 M q j k k h 1) := by
  unfold Next
  rw [step_branch (c := .eq 2 3) (t := 7) rfl,if_pos (by rfl)]
  rfl

variable [DecidableEq V] [Fintype V]

/-- Visited frames in chronological order. Every call is identified
by its original position, graph and vertex. -/
def visits (j i : ℕ) : Frames V → List (ℕ × Indexed.Data V × V)
  | [] => []
  | (g,v)::F => visits j (i+1) F ++
      if (unwind j F).1.isSome then [(i,g,v)] else []

/-- Separate clocks for controller instructions and calls. The only
port accepts the current bank, slot and key addresses. The port can
change the memory and the success register, leaving the cursors intact. -/
inductive Trace (q : ℕ) (key : V → ℕ) (j : ℕ) :
    State 11 → State 11 → List (ℕ × Indexed.Data V × V) → ℕ → ℕ → Prop where
  | run {s u : State 11} {n : ℕ} (go : Runs (width q) program s u n) :
      Trace q key j s u [] n 0
  | port {M N : Mem} {h k i t : ℕ} {d : Indexed.Data V} {X : Mask V} {v : V}
      (call : Applied q key i h j M N d X v t) :
      Trace q key j (pc 3 M q j k i h 1)
        (pc 3 N q j k i h (insert d X v j).1.isSome.toNat) [(i,d,v)] 0 t
  | seq {s u z : State 11} {l r : List (ℕ × Indexed.Data V × V)} {a b m n : ℕ}
      (x : Trace q key j s u l a m) (y : Trace q key j u z r b n) :
      Trace q key j s z (l++r) (a+b) (m+n)

def charge (F : Frames V) (t : ℕ) := t+(4*F.length+2)

private theorem indexed_min (j : ℕ) (F : Frames V) :
    2*F.length+1 ≤ (Isolate.unwind oracleFree j F).2 := by
  induction F with
  | nil => exact le_rfl
  | cons e F ih =>
    rcases e with ⟨g,v⟩
    rw [Isolate.unwind,List.length_cons]
    dsimp only
    omega

theorem charge_le (F : Frames V) (j : ℕ) :
    charge F (unwind j F).2 ≤ 44*(Isolate.unwind oracleFree j F).2 := by
  have := (Restoration.unwind_eq F j).2
  have := indexed_min j F
  unfold charge
  omega

private theorem loop (a : Restoration.Ascent q key j i F M N t)
    (hq : 0 < q) (hf : i+F.length ≤ q) (hk : k ≤ i) :
    ∃ z c m, Trace q key j (pc 0 M q j k (i+F.length) 0 1) z (visits j i F) c m ∧
      c ≤ 6*F.length ∧ c+m ≤ t+4*F.length ∧
      (if (unwind j F).1.isSome then z = pc 0 N q j k i (bank q F) 1
       else z.data.mem = N ∧ step (width q) program z = .halt 0) := by
  induction a with
  | nil h => exact ⟨_,0,0,.run (.refl _),le_rfl,by simp,rfl⟩
  | @skip M N i t F g v tail fail ih =>
    rw [List.length_cons] at hf ⊢
    obtain ⟨z,c,m,go,hc,ht,he⟩ := ih (by omega) (by omega)
    rw [visits,fail]
    simp only [fail,Option.isSome_none,if_false,Bool.false_eq_true,List.append_nil,
      unwind] at he ⊢
    rw [show i+(F.length+1) = i+1+F.length by omega]
    exact ⟨z,c,m,go,by omega,by omega,he⟩
  | @use M T N i t r F g v X tail ok call ih =>
    rw [List.length_cons] at hf ⊢
    obtain ⟨z,c,m,go,hc,ht,he⟩ := ih (by omega) (by omega)
    simp only [ok,Option.isSome_some,if_true] at he
    subst z
    let res := (insert g X v j).1.isSome
    have back₁ := back hq hk (show i+1 ≤ q by omega) T j (bank q F)
    have swap₁ := swap hq (Restoration.bank_range q F) N j k i res
    have link := (go.seq (.run back₁)).seq ((Trace.port (k := k) call).seq (.run swap₁))
    simp only [List.append_nil,Nat.add_zero,Nat.zero_add] at link
    rw [show i+(F.length+1) = i+1+F.length by omega]
    simp only [visits,unwind,ok,Option.isSome_some,if_true,bank]
    refine ⟨_,_,_,link,by omega,by omega,?_⟩
    change if res then _ else _
    cases e : res
    · exact ⟨rfl,step_halt (s := pc 6 N q j k i _ 0) (i := 0) rfl⟩
    · rfl

/-- End of one budget trial. A successful trial also leaves the return
bank in register 8. A failed trial does not visit any further frame. -/
structure Executed (q : ℕ) (key : V → ℕ) (j i : ℕ) (F : Frames V)
    (M N : Mem) (t : ℕ) : Prop where
  ascent : Restoration.Ascent q key j i F M N t
  start : Words (width q) M → (entry M q j i F.length).data.Bounded (width q)
  trace : ∃ z c m, Trace q key j (entry M q j i F.length) z (visits j i F) c m ∧
    z.data.mem = N ∧ step (width q) program z = .halt (unwind j F).1.isSome.toNat ∧
    ((unwind j F).1.isSome = true → z.data.regs 8 = bank q F) ∧
    c+1 ≤ 6*F.length+2 ∧ c+1+m ≤ charge F t

theorem execute (a : Restoration.Ascent q key j i F M N t) (hq : 0 < q)
    (hf : i+F.length ≤ q) (hj : j ≤ q) :
    Executed q key j i F M N t := by
  refine ⟨a,initial hq hj hf,?_⟩
  obtain ⟨z,c,m,go,hc,ht,he⟩ := loop a hq hf (le_refl i)
  unfold charge
  cases e : (unwind j F).1.isSome with
  | false =>
    rw [e,if_neg (by decide)] at he
    exact ⟨z,c,m,go,he.1,he.2,by simp,by omega,by omega⟩
  | true =>
    rw [e,if_pos rfl] at he
    subst z
    have finish := go.seq (.run (.single (stop N q j i (bank q F))))
    rw [List.append_nil,Nat.add_zero] at finish
    exact ⟨_,_,_,finish,rfl,step_halt (i := 1) (s := pc 7 N q j i i (bank q F) 1) rfl,
      fun _ => rfl,by omega,by omega⟩

/-- The port input includes the actual memory word selected by the
key cursor. The insertion flag may launch a compression. The bit
returned to this controller is the success of the whole insertion. -/
theorem port (a : Applied q key i h j M N d X v t) :
    let g := other q h
    let W := Reinsert.enlarged d X v
    let z := Restoration.flag d X v j
    ∃ T B,
      Reinsert.Prepared (width q) M T key d X v (8*q) h g j ∧
      run (width q) Reinsert.program (Reinsert.insertTime d X v)
        ⟨0,(Reinsert.insertEntry M d (8*q) h g j (M (10*q+i))).data⟩ =
          some (z,Reinsert.insertTime d X v) ∧
      Reinsert.stored T key g = W ∧ Words (width q) T ∧
      Accumulator.Resume q key d W g j z T B ∧
      N = Restoration.delivered q g B key d X v j ∧
      Restoration.Delivery q g B N key d X v j ∧
      (Reinsert.resume oracleFree d W j z).val = (insert d X v j).1 ∧
      Reinsert.insertTime d X v + Accumulator.charge d W j z + Restoration.deliverTime d ≤ t := by
  intro g W z
  obtain ⟨T,prep,go,mem,_,wt,⟨B,ret,out,delivery⟩,agree,_,time⟩ := a.run
  rw [mem] at agree time
  refine ⟨T,B,prep,go,mem,wt,Accumulator.of_resume ret,out,delivery,agree,?_⟩
  rw [time]
  have := Accumulator.charge_le a.site.valid W j z
  exact Nat.add_le_add_right (Nat.add_le_add_left this _) _

private theorem port_words (a : Applied q key i h j M N d X v t) : Words (width q) N := by
  obtain ⟨T,B,_,_,_,ht,ret,out,_,_,_⟩ := port a
  have one : Fits (width q) 1 := fits_one (by unfold width; omega)
  have words : Words (width q) B := by
    by_cases hit : Restoration.flag d X v j = 1
    · rw [Accumulator.Resume,if_pos hit] at ret
      rw [ret]
      exact ht
    obtain ⟨U,c,x,k,r,ready,go,_⟩ := ret.measured hit
    exact (go.bounded (SubsetLoop.bounded ready.words one ready.fits (.refl _))
      (Nat.zero_le _)).1.2
  rw [out,Restoration.delivered]
  split
  · exact words
  split
  · exact words
  intro z
  unfold Slots.put
  split
  · apply one.of_le
    unfold Store.bits
    cases List.any _ _ <;> decide
  exact words z

private theorem reply_fit (hq : (pc 3 M q j k i h 1).data.Bounded (width q))
    (hn : Words (width q) N) (z : Bool) :
    (pc 3 N q j k i h z.toNat).data.Bounded (width q) := by
  have one : Fits (width q) 1 := fits_one (by unfold width; omega)
  have update : (data N q j k i h z.toNat).regs =
      ((data M q j k i h 1).set 6 z.toNat).regs := by
    funext r
    fin_cases r <;> rfl
  have ok := hq.set (i := 6) (one.of_le (show z.toNat ≤ 1 by cases z <;> decide))
  refine ⟨?_,hn⟩
  change ∀ r, Fits (width q) ((data N q j k i h z.toNat).regs r)
  rw [update]
  exact ok.1

theorem Trace.bounded {s u : State 11} {l : List (ℕ × Indexed.Data V × V)} {c m : ℕ}
    (tr : Trace q key j s u l c m) (hs : s.data.Bounded (width q)) : u.data.Bounded (width q) := by
  induction tr with
  | run go => exact go.bounded hs
  | @port M N h k i t d X v call =>
    exact reply_fit (M := M) (N := N) (q := q) (j := j) (k := k) (i := i)
      (h := h) hs (port_words call) (insert d X v j).1.isSome
  | seq _ _ left right => exact right (left hs)

theorem Executed.words (a : Executed q key j i F M N t)
    (hm : Words (width q) M) : Words (width q) N := by
  obtain ⟨_,_,_,trace,mem,_⟩ := a.trace
  rw [← mem]
  exact (trace.bounded (a.start hm)).2

end DFVS.Flat.Ascent
