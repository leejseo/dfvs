import DFVS.RamStream

/-!
# Operational semantics of the branch verifier

The stream is an input port. A successful output refers to the current
deletion mask. The machine advances its input only on rejection. The scratch
state is threaded from one packet to the next, with four single-cell writes
per vertex between tests. No instruction examines elapsed time.
-/
namespace DFVS.RamStream
open Function RamCycle RamCheck
variable {n : ℕ}

inductive Control (n : ℕ) where
  | ready (w : State n)
  | testing (pc : PC n) (w : State n)
  | erase (ok : Bool) (x : Init n)
  | grey (ok : Bool) (u : Fin n) (w : State n)
  | black (ok : Bool) (u : Fin n) (w : State n)
  | cursor (ok : Bool) (u : Fin n) (w : State n)
  | dfs (ok : Bool) (w : State n)
  | reply (accept : Bool) (w : State n)
  | halt (out : Option (Bits n))

/-- The list and the final bit bank belong to the input/output interface.
A transition can inspect the current record or advance by one record. -/
abbrev Config (n : ℕ) := Control n × List (Packet n)

def next (g : Input n) (b : ℕ) (W : Bits n) : Config n → Config n
  | (.halt r, ps) => (.halt r,ps)
  | (_,[]) => (.halt none,[])
  | (c,p::ps) =>
    match c with
    | .ready w => (.testing (.readX 0 start) w,p::ps)
    | .testing (.halt ok) w => (.erase ok (boot w),p::ps)
    | .testing pc w => (.testing (RamCheck.tick p.1 p.2 W b pc) w,p::ps)
    | .erase ok x =>
      if h : x.1.val = 0 then (.dfs ok x.2,p::ps)
      else
        let u : Fin n := ⟨x.1.val-1,by omega⟩
        (.grey ok u {x.2 with parent := update x.2.parent u none},p::ps)
    | .grey ok u w => (.black ok u {w with grey := update w.grey u false},p::ps)
    | .black ok u w => (.cursor ok u {w with black := update w.black u false},p::ps)
    | .cursor ok u w => (.erase ok (u.castSucc,{w with cursor := update w.cursor u 0}),p::ps)
    | .dfs ok w =>
      match RamCycle.step (g.withMask p.1) w with
      | .inl r => (.reply (ok && r.isNone) w,p::ps)
      | .inr t => (.dfs ok t,p::ps)
    | .reply ok w => if ok then (.halt (some p.1),[]) else (.ready w,ps)
    | .halt r => (.halt r,p::ps)

variable (g : Input n) (b : ℕ) (W : Bits n) (p : Packet n) (ps : List (Packet n))

private theorem masks (w : State n) (j : ℕ) (hj : j ≤ n) :
    (next g b W)^[3*j] (.testing (.readX 0 start) w,p::ps) =
      (.testing (.readX ⟨j,by omega⟩ (scan p.1 p.2 W j hj).1) w,p::ps) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,add_comm (3*j),iterate_add_apply,ih (by omega)]
    simp only [iterate_succ_apply,iterate_zero_apply,next,RamCheck.tick,
      dif_pos (show j < n from hj),scan,RamCheck.step]
    rfl

private theorem eraseSteps (ok : Bool) (x : Init n) (j : ℕ) (hj : x.1.val = j) :
    (next g b W)^[4*j] (.erase ok x,p::ps) =
      (.erase ok (clearTick^[j] x),p::ps) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have h : x.1.val ≠ 0 := by omega
    have he : (next g b W)^[4] (.erase ok x,p::ps) = (.erase ok (clearTick x),p::ps) := by
      simp only [iterate_succ_apply,iterate_zero_apply,next,clearTick,dif_neg h]
      rfl
    rw [Nat.mul_succ,iterate_add_apply,he,iterate_succ_apply]
    apply ih
    simp only [clearTick,dif_neg h,Fin.val_castSucc]
    omega

private theorem dfsSteps (ok : Bool) {w : State n} {a : Option (Fin n)} {k : ℕ}
    (h : Runs (g.withMask p.1) w a k) :
    ∃ t, (next g b W)^[k] (.dfs ok w,p::ps) = (.reply (ok && a.isNone) t,p::ps) := by
  induction h with
  | @halt s _ _ h => exact ⟨s,by simp only [iterate_one,next,h]⟩
  | more _ h _ ih =>
    rw [iterate_succ_apply,next,h]
    exact ih

private theorem beforeDFS (w : State n) :
    (next g b W)^[4*n + (2 + (3*n + 1))] (.ready w,p::ps) =
      (.erase (RamCheck.run p.1 p.2 W b) (0,blank n),p::ps) := by
  rw [iterate_add_apply,iterate_add_apply,iterate_succ_apply (next g b W) (3*n),next,masks g b W p ps w n le_rfl]
  rw [show RamCheck.run p.1 p.2 W b = (test p.1 p.2 W b).1 by
    unfold RamCheck.run
    rw [drive_test]]
  have ht : (next g b W)^[2] (.testing (.readX ⟨n,by omega⟩
      (scan p.1 p.2 W n le_rfl).1) w,p::ps) =
      (.erase (test p.1 p.2 W b).1 (boot w),p::ps) := by
    simp [iterate_succ_apply,next,RamCheck.tick,test]
  rw [ht,eraseSteps _ _ _ _ _ _ (boot w) n rfl,clear_spec]

private theorem beforeReply (w : State n) {m : ℕ} (hm : m = g.arcs) :
    let r := check g m b W p
    ∃ j t, r.2 = j+1 ∧ (next g b W)^[j] (.ready w,p::ps) = (.reply r.1 t,p::ps) := by
  subst m
  have hd : Runs (g.withMask p.1) (blank n)
      (runFor (g.withMask p.1) (3*n+g.arcs+1)).1
      (runFor (g.withMask p.1) (3*n+g.arcs+1)).2 := (run_trace _).2
  obtain ⟨t,ht⟩ := dfsSteps g b W p ps (RamCheck.run p.1 p.2 W b) hd
  let k := (runFor (g.withMask p.1) (3*n+g.arcs+1)).2
  refine ⟨k + (1 + (4*n + (2 + (3*n+1)))),t,?_,?_⟩
  · dsimp only [check,k]
    omega
  · rw [iterate_add_apply,iterate_add_apply,beforeDFS,iterate_one,next]
    rw [dif_pos (by rfl)]
    exact ht

theorem packet_trace (w : State n) {m : ℕ} (hm : m = g.arcs) :
    let r := check g m b W p
    ∃ t, (next g b W)^[r.2] (.ready w,p::ps) =
      if r.1 then (.halt (some p.1),[]) else (.ready t,ps) := by
  obtain ⟨j,t,hj,ht⟩ := beforeReply g b W p ps w hm
  refine ⟨t,?_⟩
  rw [hj,iterate_succ_apply',ht,next]

/-- The charge in consume suffices to run the transition function until
halt on the input stream. No condition is placed on the initial scratch. -/
theorem trace (w : State n) {m : ℕ} (hm : m = g.arcs) :
    let r := consume g m b W ps
    (next g b W)^[r.2] (.ready w,ps) = (.halt r.1,[]) := by
  induction ps generalizing w with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨t,ht⟩ := packet_trace g b W p ps w hm
    rw [consume]
    by_cases h : (check g m b W p).1 = true
    · simpa only [if_pos h] using ht
    · rw [if_neg h] at ht
      simp only [if_neg h]
      rw [add_comm,iterate_add_apply,ht]
      exact ih t

def Halted (x : Config n) : Prop := ∃ r, x.1 = .halt r

private theorem fixed {x : Config n} (h : Halted x) : next g b W x = x := by
  obtain ⟨c,ps⟩ := x
  obtain ⟨r,hr⟩ := h
  change c = .halt r at hr
  rw [hr]
  rfl

/-- Just before the final step, the machine is either waiting for the
end signal or about to accept the current proposal. -/
private theorem lastStep (w : State n) {m : ℕ} (hm : m = g.arcs) :
    ∃ j, (consume g m b W ps).2 = j+1 ∧
      ¬ Halted ((next g b W)^[j] (.ready w,ps)) := by
  induction ps generalizing w with
  | nil => exact ⟨0,rfl,by simp [Halted]⟩
  | cons p ps ih =>
    rw [consume]
    by_cases h : (check g m b W p).1 = true
    · obtain ⟨j,t,hj,ht⟩ := beforeReply g b W p ps w hm
      exact ⟨j,by simp only [if_pos h,hj],by rw [ht]; simp [Halted]⟩
    · obtain ⟨t,ht⟩ := packet_trace g b W p ps w hm
      rw [if_neg h] at ht
      obtain ⟨j,hj,ha⟩ := ih t
      refine ⟨j + (check g m b W p).2,?_,?_⟩
      · simp only [if_neg h,hj]
        omega
      · rw [iterate_add_apply,ht]
        exact ha

/-- The charged time is exactly the first halt, even with stale scratch
and even if the verifier stops before the last record. -/
theorem halted_iff (w : State n) {m : ℕ} (hm : m = g.arcs) (i : ℕ) :
    Halted ((next g b W)^[i] (.ready w,ps)) ↔ (consume g m b W ps).2 ≤ i := by
  constructor
  · intro h
    obtain ⟨j,hj,ha⟩ := lastStep g b W ps w hm
    by_contra! hi
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
    rw [hd,add_comm,iterate_add_apply,iterate_fixed (fixed g b W h)] at ha
    exact ha h
  · intro h
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd,add_comm,iterate_add_apply,trace g b W ps w hm]
    rw [iterate_fixed (show next g b W (.halt (consume g m b W ps).1,[]) =
      (.halt (consume g m b W ps).1,[]) from rfl)]
    exact ⟨_,rfl⟩

/-- Read only the control tag, leaving an accepted mask in its bank. -/
def output : Control n → Option (Option (Bits n))
  | .halt r => some r
  | _ => none

private theorem output_iff (x : Config n) : (output x.1).isSome = true ↔ Halted x := by
  rcases x with ⟨c,l⟩
  cases c <;> simp [output,Halted]

private instance (x : Config n) : Decidable (Halted x) :=
  decidable_of_iff _ (output_iff x)

def Stops (x : Config n) := ∃ j, Halted ((next g b W)^[j] x)

private theorem smaller {x : Config n} (h : Stops g b W x) (ha : ¬Halted x) :
    ∃ j, j < Nat.find h ∧ Halted ((next g b W)^[j] (next g b W x)) := by
  have ht := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he,iterate_zero_apply] at ht
    exact (ha ht).elim
  | succ j =>
    rw [he,iterate_succ_apply] at ht
    exact ⟨j,lt_add_one _,ht⟩

private theorem tailStops {x : Config n} (h : Stops g b W x) (ha : ¬Halted x) :
    Stops g b W (next g b W x) := by
  obtain ⟨j,_,hj⟩ := smaller g b W h ha
  exact ⟨j,hj⟩

/-- Execute next until the first halt. Only the termination proof uses
the existence of a deadline. The elapsed time is an observation. -/
def loop (x : Config n) (h : Stops g b W x) : Option (Bits n) × ℕ :=
  if ha : Halted x then ((output x.1).join,0)
  else
    let r := loop (next g b W x) (tailStops g b W h ha)
    (r.1,r.2+1)
termination_by Nat.find h
decreasing_by
  obtain ⟨j,hj,ht⟩ := smaller g b W h ha
  exact lt_of_le_of_lt (Nat.find_min' _ ht) hj

private theorem loop_at {x : Config n} (h : Stops g b W x)
    {r : Option (Bits n)} {j : ℕ} (he : (next g b W)^[j] x = (.halt r,[]))
    (hf : ∀ i < j, ¬Halted ((next g b W)^[i] x)) :
    loop g b W x h = (r,j) := by
  induction j generalizing x with
  | zero =>
    rw [iterate_zero_apply] at he
    subst x
    rw [loop,dif_pos (show Halted (.halt r,[]) from ⟨r,rfl⟩)]
    rfl
  | succ j ih =>
    have ha : ¬Halted x := hf 0 (by omega)
    rw [iterate_succ_apply] at he
    have ht : ∀ i < j, ¬Halted ((next g b W)^[i] (next g b W x)) := by
      intro i hi
      rw [← iterate_succ_apply]
      exact hf _ (by omega)
    rw [loop,dif_neg ha,ih (tailStops g b W h ha) he ht]

def machine (w : State n) : Option (Bits n) × ℕ :=
  loop g b W (.ready w,ps)
    ⟨_,(halted_iff g b W ps w rfl (consume g g.arcs b W ps).2).mpr le_rfl⟩

theorem machine_eq (w : State n) :
    machine g b W ps w = consume g g.arcs b W ps := by
  apply loop_at g b W _ (trace g b W ps w rfl)
  intro i hi
  exact mt (halted_iff g b W ps w rfl i).mp (Nat.not_le.mpr hi)

end DFVS.RamStream
