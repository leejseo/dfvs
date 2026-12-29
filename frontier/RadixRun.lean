import RadixStep

/-! # Scalar correctness and bounds for all four digit families -/
namespace DFVS.Flat.RadixStep
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words)

variable {w h b i j n k d s : ℕ} {M : Mem} {q : Request}

def Request.cost : Request → ℕ
  | .pick _ k => 6*k+8
  | .cut _ => 7
  | .options _ s => 6*s+18
  | .slot i => 4*i+8

def Request.Valid (h b : ℕ) : Request → Prop
  | .pick n k => n ≤ h ∧ k ≤ n
  | .cut z => z ≤ b
  | .options d s => d ≤ b ∧ s ≤ h
  | .slot i => i ≤ h ∧ RamTicket.Fits h b (period i)

theorem Request.Valid.pos (ha : q.Valid h b) : 0 < q.radix := by
  cases q with
  | pick n k => exact Nat.choose_pos ha.2
  | options d s =>
    exact lt_min (Nat.pow_pos (by decide))
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.choose_pos (by omega)))
  | cut z => exact Nat.pow_pos (by decide)
  | slot i => exact period_pos i

theorem scalar (hw : RamTicket.wordBits h b ≤ w) {n : ℕ} (hn : n ≤ 4*(h+b)+1) :
    Fits w (2^n) := by
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  unfold RamTicket.wordBits at hw
  omega

theorem small (hw : RamTicket.wordBits h b ≤ w) {n : ℕ} (hn : n ≤ h+b+3) : Fits w n := by
  exact lt_of_le_of_lt (by unfold RamTicket.wordBits at hw; omega : n ≤ w) Nat.lt_two_pow_self

theorem bounded (hw : RamTicket.wordBits h b ≤ w) (hm : Words w M)
    (hj : Fits w j) (ha : q.Valid h b) : (entry M j q).data.Bounded w := by
  refine ⟨?_,by cases q <;> exact hm⟩
  intro a
  cases q <;> simp only [Request.Valid] at ha <;> fin_cases a <;>
    first | exact hj | apply small hw; simp [Bank.data,entry] <;> omega

def Result (w j : ℕ) (M : Mem) (q : Request) : Prop :=
  ∃ x t, Run w 0 (entry M j q) 20 x t ∧ x.mem = M ∧ x.out = j ∧ x.r = q.radix ∧
    t+3 ≤ q.cost

theorem cutRun (hw : RamTicket.wordBits h b ≤ w) (ha : n ≤ b) :
    Result w j M (.cut n) := by
  let x := entry M j (.cut n)
  let y := {x with t := 2*n}
  let z := {y with r := 2^(2*n)}
  have h₀ : Next w program (x.atPC 0) (x.atPC 23) := by
    unfold Next
    rw [step_branch (c := .eq 4 1) (t := 23) rfl,
      if_pos (show (Cond.eq 4 1).Holds (x.atPC 0).data from rfl)]
    rfl
  have hp := scalar hw (n := 2*n) (by omega)
  have h₁ : Next w program (x.atPC 23) (y.atPC 24) := by
    refine step_op (s := x.atPC 23) (o := .bin .mul 12 2 5) rfl ?_
    change x.data.put w 12 (2*n) = _
    rw [Data.put_of_fits (hp.of_le Nat.lt_two_pow_self.le),set_t]
  have h₂ : Next w program (y.atPC 24) (z.atPC 25) := by
    refine step_op (s := y.atPC 24) (o := .bin .shiftLeft 9 1 12) rfl ?_
    change y.data.put w 9 (1 <<< (2*n)) = _
    rw [power_value,Data.put_of_fits hp,set_r]
  refine ⟨z,4,.head _ _ _ _ h₀ (.head _ _ _ _ h₁ (.head _ _ _ _ h₂
    (.single (step_jump (s := z.atPC 25) (t := 20) rfl)))),rfl,rfl,?_,le_rfl⟩
  exact pow_mul 2 2 n

theorem slotRun (hw : RamTicket.wordBits h b ≤ w) (hi : i ≤ h) (hp : Fits w (period i)) :
    Result w j M (.slot i) := by
  let x := entry M j (.slot i)
  let y : Bank := ⟨M,3,i,0,j,i,tower i,0,0,0⟩
  let z := {y with r := period i}
  have h₀ : Next w program (x.atPC 0) (x.atPC 1) := by
    unfold Next
    rw [step_branch (c := .eq 4 1) (t := 23) rfl,
      if_neg (show ¬(Cond.eq 4 1).Holds (x.atPC 0).data from (by decide : (3:ℕ) ≠ 1))]
    rfl
  have h₁ : Next w program (x.atPC 1) (x.atPC 26) := by
    unfold Next
    rw [step_branch (c := .eq 4 3) (t := 26) rfl,
      if_pos (show (Cond.eq 4 3).Holds (x.atPC 1).data from rfl)]
    rfl
  have h₂ : Next w program (y.atPC 26) (y.atPC 30) := by
    unfold Next
    rw [step_branch (c := .eq 8 5) (t := 30) rfl,
      if_pos (show (Cond.eq 8 5).Holds (y.atPC 26).data from rfl)]
    rfl
  have h₃ : Next w program (y.atPC 30) (z.atPC 31) := by
    refine step_op (s := y.atPC 30) (o := .bin .mul 9 9 9) rfl ?_
    change y.data.put w 9 (tower i*tower i) = _
    rw [← sq,← period.eq_def,Data.put_of_fits hp,set_r]
  have go : Run w 26 x 26 y (4*i) := towerLoop (small hw (by omega)) hp le_rfl
  refine ⟨z,4*i+5,.head _ _ _ _ h₀ (.head _ _ _ _ h₁ (go.trans
    (.head _ _ _ _ h₂ (.head _ _ _ _ h₃ (.single (step_jump (s := z.atPC 31) (t := 20) rfl)))))),
    rfl,rfl,rfl,?_⟩
  rw [Request.cost]

theorem pickRun (hw : RamTicket.wordBits h b ≤ w) (hn : n ≤ h) (hk : k ≤ n) :
    Result w j M (.pick n k) := by
  let x := entry M j (.pick n k)
  have h₀ : Next w program (x.atPC 0) (x.atPC 1) := by
    unfold Next
    rw [step_branch (c := .eq 4 1) (t := 23) rfl,
      if_neg (show ¬(Cond.eq 4 1).Holds (x.atPC 0).data from (by decide : (0:ℕ) ≠ 1))]
    rfl
  have h₁ : Next w program (x.atPC 1) (x.atPC 2) := by
    unfold Next
    rw [step_branch (c := .eq 4 3) (t := 26) rfl,
      if_neg (show ¬(Cond.eq 4 3).Holds (x.atPC 1).data from (by decide : (0:ℕ) ≠ 3))]
    rfl
  have h₂ : Next w program (x.atPC 2) (x.atPC 9) := by
    unfold Next
    rw [step_branch (c := .eq 4 0) (t := 9) rfl,
      if_pos (show (Cond.eq 4 0).Holds (x.atPC 2).data from rfl)]
    rfl
  obtain ⟨s,go⟩ := binomial (M := M) (j := j) (m := 0) (u := 0) (v := 0) (t := 0)
    (n := n) (k := k) (small hw (by omega)) (small hw (by omega)) (scalar hw (by omega))
  let y : Bank := ⟨M,0,n,k,j,k,n.choose k,0,0,s⟩
  have h₃ : Next w program (y.atPC 15) (y.atPC 20) := by
    unfold Next
    rw [step_branch (c := .eq 4 0) (t := 20) rfl,
      if_pos (show (Cond.eq 4 0).Holds (y.atPC 15).data from rfl)]
    rfl
  refine ⟨y,6*k+5,.head _ _ _ _ h₀ (.head _ _ _ _ h₁
    (.head _ _ _ _ h₂ (go.trans (.single h₃)))),rfl,rfl,rfl,?_⟩
  rw [Request.cost]

theorem optionRun (hw : RamTicket.wordBits h b ≤ w) (hd : d ≤ b) (hs : s ≤ h) :
    Result w j M (.options d s) := by
  let x := entry M j (.options d s)
  have h₀ : Next w program (x.atPC 0) (x.atPC 1) := by
    unfold Next
    rw [step_branch (c := .eq 4 1) (t := 23) rfl,
      if_neg (show ¬(Cond.eq 4 1).Holds (x.atPC 0).data from (by decide : (2:ℕ) ≠ 1))]
    rfl
  have h₁ : Next w program (x.atPC 1) (x.atPC 2) := by
    unfold Next
    rw [step_branch (c := .eq 4 3) (t := 26) rfl,
      if_neg (show ¬(Cond.eq 4 3).Holds (x.atPC 1).data from (by decide : (2:ℕ) ≠ 3))]
    rfl
  have h₂ : Next w program (x.atPC 2) (x.atPC 3) := by
    unfold Next
    rw [step_branch (c := .eq 4 0) (t := 9) rfl,
      if_neg (show ¬(Cond.eq 4 0).Holds (x.atPC 2).data from (by decide : (2:ℕ) ≠ 0))]
    rfl
  have start := optionStart x (scalar hw (by change 3*(d+s) ≤ _; omega))
    (scalar hw (by change d+s+1 ≤ _; omega))
  have hp := scalar hw (n := 2*(2*(d+s))) (by omega)
  have hn : Fits w (2*(d+s)) := hp.of_le ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans Nat.lt_two_pow_self.le)
  obtain ⟨t,go⟩ := binomial (M := M) (j := j) (m := 2)
    (u := 2^(3*(d+s))) (v := 2^(d+s+1)) (t := 0) (k := s)
    hn (small hw (by omega)) hp
  let y : Bank := ⟨M,2,2*(d+s),s,j,s,(2*(d+s)).choose s,2^(3*(d+s)),2^(d+s+1),t⟩
  have mul : Fits w (2^(d+s+1)*(2*(d+s)).choose s) := by
    apply Fits.of_le _ (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _))
    rw [← pow_add]
    exact scalar hw (by omega)
  obtain ⟨u,hu,finish⟩ := optionEnd y rfl mul
  change Run w 3 x 9 ⟨M,2,(d+s)*2,s,j,0,1,2^(3*(d+s)),2^(d+s+1),0⟩ 6 at start
  rw [mul_comm (d+s) 2] at start
  have tr := (start.trans go).trans finish
  refine ⟨_,_,.head _ _ _ _ h₀ (.head _ _ _ _ h₁ (.head _ _ _ _ h₂ tr)),rfl,rfl,?_,?_⟩
  · change min (2^(3*(d+s))) _ = cap d s
    rw [cap,pow_mul]
    rfl
  rw [Request.cost]
  omega

theorem evaluate (hw : RamTicket.wordBits h b ≤ w) (ha : q.Valid h b) :
    Result w j M q := by
  cases q with
  | pick n k => exact pickRun hw ha.1 ha.2
  | cut z => exact cutRun hw ha
  | options d s => exact optionRun hw ha.1 ha.2
  | slot i => exact slotRun hw ha.1 (Fits.mono ha.2 hw)

structure Written (w j : ℕ) (M : Mem) (q : Request) : Prop where
  initial : (entry M j q).data.Bounded w
  words : Words w (Function.update M j q.maximum)
  trace : ∃ x t, Run w 0 (entry M j q) 22 x t ∧
    x.mem = Function.update M j q.maximum ∧ t+1 ≤ q.cost ∧
    step w program (x.atPC 22) = .halt q.maximum

theorem execute (hw : RamTicket.wordBits h b ≤ w) (hm : Words w M)
    (hj : Fits w j) (ha : q.Valid h b) : Written w j M q := by
  have init := bounded hw hm hj ha
  obtain ⟨x,t,go,mem,out,rad,hc⟩ := evaluate (M := M) (j := j) hw ha
  have f : Fits w x.r := (Runs.bounded go init).1 9
  have done := go.trans (write x f)
  let y := {x with mem := Function.update x.mem x.out (x.r-1), r := x.r-1}
  have he : y.mem = Function.update M j q.maximum := by simp only [y,mem,out,rad,Request.maximum]
  have hw' : Words w y.mem := (Runs.bounded done init).2
  refine ⟨init,he ▸ hw',y,t+2,done,he,hc,?_⟩
  rw [step_halt (i := 9) rfl]
  change Outcome.halt (x.r-1) = _
  rw [rad]
  rfl

theorem Written.halt (tr : Written w j M q) :
    ∃ t ≤ q.cost, run w program q.cost ((entry M j q).atPC 0) = some (q.maximum,t) := by
  obtain ⟨x,t,go,_,ht,stop⟩ := tr.trace
  exact ⟨t+1,ht,run_mono (Executes.of_runs go (Executes.halt stop)).run_eq ht⟩

end DFVS.Flat.RadixStep
