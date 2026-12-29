import ProfileParse

/-!
# A common instruction list for the individual ticket maxima

Modes zero and two share the loop for exact binomial coefficients.
Mode one takes a power for a cut. Mode three iterates a left shift to
obtain a tower, then squares it. Every path writes the radix minus one.
-/
namespace DFVS.Flat.RadixStep
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words)

inductive Request where
  | pick (n k : ℕ)
  | cut (z : ℕ)
  | options (d s : ℕ)
  | slot (i : ℕ)

def Request.radix : Request → ℕ
  | .pick n k => n.choose k
  | .cut z => 4^z
  | .options d s => cap d s
  | .slot i => period i

def Request.maximum (q : Request) := q.radix - 1

def program : Program .standard 13 := [
  -- 0. Modes 1 and 3 take direct power paths. Mode 0 starts at the binomial loop.
  .branch (.eq 4 1) 23, .branch (.eq 4 3) 26, .branch (.eq 4 0) 9,
  -- 3. For an option compute both factors and the upper argument of the binomial.
  .op (.bin .add 5 5 6), .op (.bin .mul 10 3 5), .op (.bin .shiftLeft 10 1 10),
  .op (.bin .add 11 5 1), .op (.bin .shiftLeft 11 1 11), .op (.bin .mul 5 5 2),
  -- 9. Running coefficient in register 9. Index in register 8.
  .branch (.eq 8 6) 15, .op (.bin .sub 12 5 8), .op (.bin .mul 9 9 12),
  .op (.bin .add 8 8 1), .op (.bin .div 9 9 8), .jump 9,
  -- 15. For an option multiply and take the minimum.
  .branch (.eq 4 0) 20, .op (.bin .mul 9 11 9), .branch (.lt 9 10) 20,
  .op (.copy 9 10), .jump 20,
  -- 20. Store and halt.
  .op (.bin .sub 9 9 1), .op (.store 7 9), .halt 9,
  -- 23. Cut.
  .op (.bin .mul 12 2 5), .op (.bin .shiftLeft 9 1 12), .jump 20,
  -- 26. Slot.
  .branch (.eq 8 5) 30, .op (.bin .shiftLeft 9 1 9), .op (.bin .add 8 8 1),
  .jump 26, .op (.bin .mul 9 9 9), .jump 20]

theorem fixed : program.length = 32 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  mode : ℕ
  a : ℕ
  b : ℕ
  out : ℕ
  i : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  t : ℕ

def Bank.data (x : Bank) : Data 13 :=
  ⟨![0,1,2,3,x.mode,x.a,x.b,x.out,x.i,x.r,x.u,x.v,x.t],x.mem⟩

def Bank.atPC (x : Bank) (p : ℕ) : State 13 := ⟨p,x.data⟩
abbrev Run (w p : ℕ) (a : Bank) (q : ℕ) (b : Bank) (t : ℕ) :=
  Runs w program (a.atPC p) (b.atPC q) t

def entry (M : Mem) (j : ℕ) : Request → Bank
  | .pick n k => ⟨M,0,n,k,j,0,1,0,0,0⟩
  | .cut z => ⟨M,1,z,0,j,0,1,0,0,0⟩
  | .options d s => ⟨M,2,d,s,j,0,1,0,0,0⟩
  | .slot i => ⟨M,3,i,0,j,0,1,0,0,0⟩

variable {w j n k u v t m i : ℕ} {M : Mem}

theorem set_a (x : Bank) (y : ℕ) :
    x.data.set 5 y = ({x with a := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext a; fin_cases a <;> rfl

theorem set_i (x : Bank) (y : ℕ) :
    x.data.set 8 y = ({x with i := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext a; fin_cases a <;> rfl

theorem set_r (x : Bank) (y : ℕ) :
    x.data.set 9 y = ({x with r := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext a; fin_cases a <;> rfl

theorem set_u (x : Bank) (y : ℕ) :
    x.data.set 10 y = ({x with u := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext a; fin_cases a <;> rfl

theorem set_v (x : Bank) (y : ℕ) :
    x.data.set 11 y = ({x with v := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext a; fin_cases a <;> rfl

theorem set_t (x : Bank) (y : ℕ) :
    x.data.set 12 y = ({x with t := y} : Bank).data := by
  refine Data.ext ?_ rfl
  funext a; fin_cases a <;> rfl

theorem write (x : Bank) (hf : Fits w x.r) :
    Run w 20 x 22 {x with mem := Function.update x.mem x.out (x.r-1), r := x.r-1} 2 := by
  let y := {x with r := x.r-1}
  have a : Next w program (x.atPC 20) (y.atPC 21) := by
    refine step_op (s := x.atPC 20) (o := .bin .sub 9 9 1) rfl ?_
    change x.data.put w 9 (x.r-1) = _
    rw [Data.put_of_fits (hf.of_le (Nat.sub_le _ _)),set_r]
  exact .head _ _ _ _ a (.single (step_op (s := y.atPC 21) (o := .store 7 9) rfl rfl))

theorem binStep (x : Bank) (hi : x.i < x.b) (hn : Fits w x.a) (hk : Fits w x.b)
    (hf : Fits w (x.r * (x.a-x.i))) :
    Run w 9 x 9
      {x with i := x.i+1, r := x.r*(x.a-x.i)/(x.i+1), t := x.a-x.i} 6 := by
  let a := {x with t := x.a-x.i}
  let b := {a with r := x.r*(x.a-x.i)}
  let c := {b with i := x.i+1}
  let d := {c with r := x.r*(x.a-x.i)/(x.i+1)}
  have test : Next w program (x.atPC 9) (x.atPC 10) := by
    unfold Next
    rw [step_branch (c := .eq 8 6) (t := 15) rfl,
      if_neg (show ¬(Cond.eq 8 6).Holds (x.atPC 9).data from hi.ne)]
    rfl
  have h₁ : Next w program (x.atPC 10) (a.atPC 11) := by
    refine step_op (s := x.atPC 10) (o := .bin .sub 12 5 8) rfl ?_
    change x.data.put w 12 (x.a-x.i) = _
    rw [Data.put_of_fits (hn.of_le (Nat.sub_le _ _)),set_t]
  have h₂ : Next w program (a.atPC 11) (b.atPC 12) := by
    refine step_op (s := a.atPC 11) (o := .bin .mul 9 9 12) rfl ?_
    change a.data.put w 9 (x.r*(x.a-x.i)) = _
    rw [Data.put_of_fits hf,set_r]
  have h₃ : Next w program (b.atPC 12) (c.atPC 13) := by
    refine step_op (s := b.atPC 12) (o := .bin .add 8 8 1) rfl ?_
    change b.data.put w 8 (x.i+1) = _
    rw [Data.put_of_fits (hk.of_le hi),set_i]
  have h₄ : Next w program (c.atPC 13) (d.atPC 14) := by
    refine step_op (s := c.atPC 13) (o := .bin .div 9 9 8) rfl ?_
    change c.data.put w 9 (x.r*(x.a-x.i)/(x.i+1)) = _
    rw [Data.put_of_fits (hf.of_le (Nat.div_le_self _ _)),set_r]
  exact .head _ _ _ _ test (.head _ _ _ _ h₁ (.head _ _ _ _ h₂
    (.head _ _ _ _ h₃ (.head _ _ _ _ h₄ (.single (step_jump (s := d.atPC 14) (t := 9) rfl))))))

theorem binLoop (hn : Fits w n) (hk : Fits w k) (hp : Fits w (2^(2*n))) (hi : i ≤ k) :
    ∃ s, Run w 9 ⟨M,m,n,k,j,0,1,u,v,t⟩ 9 ⟨M,m,n,k,j,i,n.choose i,u,v,s⟩ (6*i) := by
  induction i with
  | zero =>
    simp only [Nat.choose]
    exact ⟨t,.refl _⟩
  | succ i ih =>
    obtain ⟨s,go⟩ := ih (by omega)
    have h := binStep ⟨M,m,n,k,j,i,n.choose i,u,v,s⟩ hi hn hk
      (hp.of_le (by simpa only [RamTicket.binom_eq] using RamTicket.binom_numerator n i))
    have he : n.choose i*(n-i)/(i+1) = n.choose (i+1) := by
      rw [← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos _)]
    rw [Nat.mul_succ,← he]
    exact ⟨_,go.trans h⟩

theorem binomial (hn : Fits w n) (hk : Fits w k) (hp : Fits w (2^(2*n))) :
    ∃ s, Run w 9 ⟨M,m,n,k,j,0,1,u,v,t⟩ 15 ⟨M,m,n,k,j,k,n.choose k,u,v,s⟩ (6*k+1) := by
  obtain ⟨s,go⟩ := binLoop (M := M) (j := j) (m := m) (u := u) (v := v) (t := t) hn hk hp le_rfl
  let x : Bank := ⟨M,m,n,k,j,k,n.choose k,u,v,s⟩
  refine ⟨s,go.trans (.single ?_)⟩
  unfold Next
  rw [step_branch (c := .eq 8 6) (t := 15) rfl,
    if_pos (show (Cond.eq 8 6).Holds (x.atPC 9).data from rfl)]
  rfl

theorem power_value (n : ℕ) : 1 <<< n = 2^n := RamTicket.power_eq n

theorem optionStart (x : Bank) (hu : Fits w (2^(3*(x.a+x.b))))
    (hv : Fits w (2^(x.a+x.b+1))) :
    Run w 3 x 9
      {x with a := (x.a+x.b)*2, u := 2^(3*(x.a+x.b)), v := 2^(x.a+x.b+1)} 6 := by
  let p := {x with a := x.a+x.b}
  let q := {p with u := 3*p.a}
  let r := {q with u := 2^(3*p.a)}
  let s := {r with v := p.a+1}
  let t := {s with v := 2^(p.a+1)}
  have ha : Fits w (3*p.a) := hu.of_le Nat.lt_two_pow_self.le
  have hb : Fits w (p.a+1) := hv.of_le Nat.lt_two_pow_self.le
  have h₁ : Next w program (x.atPC 3) (p.atPC 4) := by
    refine step_op (s := x.atPC 3) (o := .bin .add 5 5 6) rfl ?_
    change x.data.put w 5 p.a = _
    rw [Data.put_of_fits (hb.of_le (Nat.le_succ _)),set_a]
  have h₂ : Next w program (p.atPC 4) (q.atPC 5) := by
    refine step_op (s := p.atPC 4) (o := .bin .mul 10 3 5) rfl ?_
    change p.data.put w 10 (3*p.a) = _
    rw [Data.put_of_fits ha,set_u]
  have h₃ : Next w program (q.atPC 5) (r.atPC 6) := by
    refine step_op (s := q.atPC 5) (o := .bin .shiftLeft 10 1 10) rfl ?_
    change q.data.put w 10 (1 <<< (3*(x.a+x.b))) = _
    rw [power_value,Data.put_of_fits hu,set_u]
  have h₄ : Next w program (r.atPC 6) (s.atPC 7) := by
    refine step_op (s := r.atPC 6) (o := .bin .add 11 5 1) rfl ?_
    change r.data.put w 11 (p.a+1) = _
    rw [Data.put_of_fits hb,set_v]
  have h₅ : Next w program (s.atPC 7) (t.atPC 8) := by
    refine step_op (s := s.atPC 7) (o := .bin .shiftLeft 11 1 11) rfl ?_
    change s.data.put w 11 (1 <<< (x.a+x.b+1)) = _
    rw [power_value,Data.put_of_fits hv,set_v]
  have h₆ : Next w program (t.atPC 8) (({t with a := p.a*2} : Bank).atPC 9) := by
    refine step_op (s := t.atPC 8) (o := .bin .mul 5 5 2) rfl ?_
    change t.data.put w 5 (p.a*2) = _
    rw [Data.put_of_fits (ha.of_le (by omega : p.a*2 ≤ 3*p.a)),set_a]
  exact .head _ _ _ _ h₁ (.head _ _ _ _ h₂ (.head _ _ _ _ h₃
    (.head _ _ _ _ h₄ (.head _ _ _ _ h₅ (.single h₆)))))

theorem optionEnd (x : Bank) (hm : x.mode = 2) (hf : Fits w (x.v*x.r)) :
    ∃ n ≤ 5, Run w 15 x 20 {x with r := min x.u (x.v*x.r)} n := by
  let a := {x with r := x.v*x.r}
  let b := {a with r := a.u}
  have test : Next w program (x.atPC 15) (x.atPC 16) := by
    unfold Next
    rw [step_branch (c := .eq 4 0) (t := 20) rfl,
      if_neg (show ¬(Cond.eq 4 0).Holds (x.atPC 15).data from show x.mode ≠ 0 by omega)]
    rfl
  have mul : Next w program (x.atPC 16) (a.atPC 17) := by
    refine step_op (s := x.atPC 16) (o := .bin .mul 9 11 9) rfl ?_
    change x.data.put w 9 (x.v*x.r) = _
    rw [Data.put_of_fits hf,set_r]
  by_cases hl : x.v*x.r < x.u
  · rw [min_eq_right hl.le]
    refine ⟨3,by decide,.head _ _ _ _ test (.head _ _ _ _ mul (.single ?_))⟩
    unfold Next
    rw [step_branch (c := .lt 9 10) (t := 20) rfl,
      if_pos (show (Cond.lt 9 10).Holds (a.atPC 17).data from hl)]
    rfl
  rw [min_eq_left (not_lt.mp hl)]
  have big : Next w program (a.atPC 17) (a.atPC 18) := by
    unfold Next
    rw [step_branch (c := .lt 9 10) (t := 20) rfl,
      if_neg (show ¬(Cond.lt 9 10).Holds (a.atPC 17).data from hl)]
    rfl
  have copy : Next w program (a.atPC 18) (b.atPC 19) :=
    step_op (s := a.atPC 18) (o := .copy 9 10) rfl (congrArg some (set_r a _))
  exact ⟨5,le_rfl,.head _ _ _ _ test (.head _ _ _ _ mul (.head _ _ _ _ big
    (.head _ _ _ _ copy (.single (step_jump (s := b.atPC 19) (t := 20) rfl)))))⟩

theorem slotStep (x : Bank) (hi : x.i < x.a) (ha : Fits w x.a) (hr : Fits w (2^x.r)) :
    Run w 26 x 26 {x with r := 2^x.r,i := x.i+1} 4 := by
  let a := {x with r := 2^x.r}
  let b := {a with i := x.i+1}
  have test : Next w program (x.atPC 26) (x.atPC 27) := by
    unfold Next
    rw [step_branch (c := .eq 8 5) (t := 30) rfl,
      if_neg (show ¬(Cond.eq 8 5).Holds (x.atPC 26).data from hi.ne)]
    rfl
  have p : Next w program (x.atPC 27) (a.atPC 28) := by
    refine step_op (s := x.atPC 27) (o := .bin .shiftLeft 9 1 9) rfl ?_
    change x.data.put w 9 (1 <<< x.r) = _
    rw [power_value,Data.put_of_fits hr,set_r]
  have q : Next w program (a.atPC 28) (b.atPC 29) := by
    refine step_op (s := a.atPC 28) (o := .bin .add 8 8 1) rfl ?_
    change a.data.put w 8 (x.i+1) = _
    rw [Data.put_of_fits (ha.of_le hi),set_i]
  exact .head _ _ _ _ test (.head _ _ _ _ p (.head _ _ _ _ q
    (.single (step_jump (s := b.atPC 29) (t := 26) rfl))))

theorem towerLoop (hk : Fits w k) (hp : Fits w (period k)) (hi : i ≤ k) :
    Run w 26 (entry M j (.slot k)) 26 ⟨M,3,k,0,j,i,tower i,0,0,0⟩ (4*i) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    have hf := hp.of_le ((tower_le_period _).trans (period_mono hi))
    rw [tower_succ] at hf ⊢
    rw [Nat.mul_succ]
    exact (ih (by omega)).trans (slotStep _ hi hk hf)

end DFVS.Flat.RadixStep
