import TicketLoop

/-!
# A fixed decoder for two unary fields

Instruction zero reads a field from the live outer counter. For each
one-bit the loop stores one entry, increments its count and adds it to
the total. It skips all leading padding by testing the remaining word.
-/
namespace DFVS.Flat.FieldScan
open Cslib.WordRAM
open Induce (Mem Writes)
open Slots (Words)
open RamTicket (unpack bump)

def program : Program .standard 16 := [
  -- 0. Load the field. Decode one bit.
  .op (.load 9 5), .branch (.eq 9 0) 13, .op (.bin .mod 15 9 2),
  .op (.bin .div 9 9 2), .branch (.eq 15 0) 11,
  -- 5. Emit the next entry.
  .op (.store 7 10), .op (.bin .add 7 7 1), .op (.bin .add 11 11 1),
  .op (.bin .add 12 12 10), .op (.copy 10 8), .jump 1,
  -- 11. A zero extends the current entry.
  .op (.bin .add 10 10 1), .jump 1,
  -- 13. Switch to the second field or validate.
  .branch (.eq 8 0) 23, .op (.copy 13 11), .op (.copy 14 12),
  .op (.bin .add 5 5 1), .op (.copy 7 6), .op (.copy 8 0), .op (.copy 10 0),
  .op (.copy 11 0), .op (.copy 12 0), .jump 0,
  -- 23. The width sum must be h, lengths equal, and deletion sum at most b.
  .branch (.eq 14 3) 25, .halt 0, .branch (.eq 11 13) 27, .halt 0,
  .branch (.lt 4 12) 24, .halt 1]

theorem fixed : program.length = 29 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  h : ℕ
  b : ℕ
  i : ℕ
  z : ℕ
  j : ℕ
  d : ℕ
  n : ℕ
  x : ℕ
  r : ℕ
  s : ℕ
  count : ℕ
  total : ℕ
  bit : ℕ

def Bank.data (a : Bank) : Data 16 :=
  ⟨![0,1,2,a.h,a.b,a.i,a.z,a.j,a.d,a.n,a.x,a.r,a.s,a.count,a.total,a.bit],a.mem⟩

def Bank.atPC (a : Bank) (p : ℕ) : State 16 := ⟨p,a.data⟩

abbrev Run (w p : ℕ) (a : Bank) (q : ℕ) (b : Bank) (t : ℕ) :=
  Runs w program (a.atPC p) (b.atPC q) t

variable {w h b i z j d n x r s u v y k : ℕ} {M N : Mem}

private theorem set_i (a : Bank) (v : ℕ) :
    a.data.set 5 v = ({a with i := v} : Bank).data := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

private theorem set_j (a : Bank) (v : ℕ) :
    a.data.set 7 v = ({a with j := v} : Bank).data := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

private theorem set_d (a : Bank) (v : ℕ) :
    a.data.set 8 v = ({a with d := v} : Bank).data := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

private theorem set_n (a : Bank) (v : ℕ) :
    a.data.set 9 v = ({a with n := v} : Bank).data := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

private theorem set_x (a : Bank) (v : ℕ) :
    a.data.set 10 v = ({a with x := v} : Bank).data := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

private theorem set_r (a : Bank) (v : ℕ) :
    a.data.set 11 v = ({a with r := v} : Bank).data := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

private theorem set_s (a : Bank) (v : ℕ) :
    a.data.set 12 v = ({a with s := v} : Bank).data := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

private theorem set_count (a : Bank) (v : ℕ) :
    a.data.set 13 v = ({a with count := v} : Bank).data := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

private theorem set_total (a : Bank) (v : ℕ) :
    a.data.set 14 v = ({a with total := v} : Bank).data := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

private theorem set_bit (a : Bank) (v : ℕ) :
    a.data.set 15 v = ({a with bit := v} : Bank).data := by
  refine Data.ext ?_ rfl
  funext i; fin_cases i <;> rfl

theorem load (a : Bank) : Run w 0 a 1 {a with n := a.mem a.i} 1 := by
  refine .single ?_
  refine step_op (s := a.atPC 0) (o := .load 9 5) rfl ?_
  exact congrArg some (set_n a _)

theorem readBit (a : Bank) (hn : 0 < a.n) (hf : Fits w a.n) :
    Run w 1 a 4 {a with n := a.n/2, bit := a.n%2} 3 := by
  let c := {a with bit := a.n%2}
  have h₁ : Next w program (a.atPC 1) (a.atPC 2) := by
    unfold Next
    rw [step_branch (c := .eq 9 0) (t := 13) rfl,
      if_neg (show ¬(Cond.eq 9 0).Holds (a.atPC 1).data from Nat.ne_of_gt hn)]
    rfl
  have h₂ : Next w program (a.atPC 2) (c.atPC 3) := by
    refine step_op (s := a.atPC 2) (o := .bin .mod 15 9 2) rfl ?_
    change a.data.put w 15 (a.n%2) = some c.data
    rw [Data.put_of_fits (hf.of_le (Nat.mod_le _ _)),set_bit]
  refine .head _ _ _ _ h₁ (.head _ _ _ _ h₂ (.single ?_))
  refine step_op (s := c.atPC 3) (o := .bin .div 9 9 2) rfl ?_
  change c.data.put w 9 (a.n/2) = _
  rw [Data.put_of_fits (hf.of_le (Nat.div_le_self _ _)),set_n]

theorem zeroBit (a : Bank) (hn : 0 < a.n) (hf : Fits w a.n)
    (hz : a.n%2 = 0) (hx : Fits w (a.x+1)) :
    Run w 1 a 1 {a with n := a.n/2, x := a.x+1, bit := a.n%2} 6 := by
  let c := {a with n := a.n/2, bit := a.n%2}
  let l := {c with x := a.x+1}
  have test : Next w program (c.atPC 4) (c.atPC 11) := by
    unfold Next
    rw [step_branch (c := .eq 15 0) (t := 11) rfl,
      if_pos (show (Cond.eq 15 0).Holds (c.atPC 4).data from hz)]
    rfl
  have add : Next w program (c.atPC 11) (l.atPC 12) := by
    refine step_op (s := c.atPC 11) (o := .bin .add 10 10 1) rfl ?_
    change c.data.put w 10 (a.x+1) = _
    rw [Data.put_of_fits hx,set_x]
  exact (readBit a hn hf).trans (.head _ _ _ _ test (.head _ _ _ _ add
    (.single (step_jump (s := l.atPC 12) (t := 1) rfl))))

theorem oneBit (a : Bank) (hn : 0 < a.n) (hf : Fits w a.n) (hz : a.n%2 ≠ 0)
    (hj : Fits w (a.j+1)) (hr : Fits w (a.r+1)) (hs : Fits w (a.s+a.x)) :
    Run w 1 a 1
      {a with mem := Function.update a.mem a.j a.x, j := a.j+1,
              n := a.n/2, x := a.d, r := a.r+1, s := a.s+a.x, bit := a.n%2} 10 := by
  let c := {a with n := a.n/2, bit := a.n%2}
  let l := {c with mem := Function.update a.mem a.j a.x}
  let m := {l with j := a.j+1}
  let p := {m with r := a.r+1}
  let q := {p with s := a.s+a.x}
  let e := {q with x := a.d}
  have test : Next w program (c.atPC 4) (c.atPC 5) := by
    unfold Next
    rw [step_branch (c := .eq 15 0) (t := 11) rfl,
      if_neg (show ¬(Cond.eq 15 0).Holds (c.atPC 4).data from hz)]
    rfl
  have a₁ : Next w program (c.atPC 5) (l.atPC 6) :=
    step_op (s := c.atPC 5) (o := .store 7 10) rfl rfl
  have a₂ : Next w program (l.atPC 6) (m.atPC 7) := by
    refine step_op (s := l.atPC 6) (o := .bin .add 7 7 1) rfl ?_
    change l.data.put w 7 (a.j+1) = _
    rw [Data.put_of_fits hj,set_j]
  have a₃ : Next w program (m.atPC 7) (p.atPC 8) := by
    refine step_op (s := m.atPC 7) (o := .bin .add 11 11 1) rfl ?_
    change m.data.put w 11 (a.r+1) = _
    rw [Data.put_of_fits hr,set_r]
  have a₄ : Next w program (p.atPC 8) (q.atPC 9) := by
    refine step_op (s := p.atPC 8) (o := .bin .add 12 12 10) rfl ?_
    change p.data.put w 12 (a.s+a.x) = _
    rw [Data.put_of_fits hs,set_s]
  have a₅ : Next w program (q.atPC 9) (e.atPC 10) :=
    step_op (s := q.atPC 9) (o := .copy 10 8) rfl (congrArg some (set_x q _))
  exact (readBit a hn hf).trans (.head _ _ _ _ test (.head _ _ _ _ a₁
    (.head _ _ _ _ a₂ (.head _ _ _ _ a₃ (.head _ _ _ _ a₄ (.head _ _ _ _ a₅
      (.single (step_jump (s := e.atPC 10) (t := 1) rfl))))))))

def emit (d x : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: L => (a+x) :: L.map (·+d)

theorem emit_start (L : List ℕ) : emit d d L = L.map (·+d) := by cases L <;> rfl

theorem emit_bump (L : List ℕ) : emit d x (bump L) = emit d (x+1) L := by
  cases L with
  | nil => rfl
  | cons a L => simp only [bump,emit,show a+1+x = a+(x+1) by omega]

theorem emit_zero (L : List ℕ) : emit d x (0::L) = x :: emit d d L := by
  rw [emit,zero_add,emit_start]

theorem unpack_zero (k : ℕ) : (unpack k 0).1 = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [unpack,Nat.zero_div,Nat.zero_mod,if_true,ih,bump]

private theorem emitted (M : Mem) (j x : ℕ) : Writes M j [x] (Function.update M j x) := by
  constructor
  · exact Block.holdsList_cons_iff.mpr ⟨Function.update_self ..,Block.holdsList_nil _ _⟩
  intro z hz
  rw [List.length_singleton] at hz
  exact Function.update_of_ne (by omega) _ _

theorem scan (hd : d ≤ 1) (hn : n < 2^k) (hf : Fits w n)
    (hj : Fits w (j+k)) (hr : Fits w (r+k)) (hs : Fits w (s+x+k)) :
    let R := emit d x (unpack k n).1
    ∃ N a t y', Writes M j R N ∧ t ≤ 10*k ∧
      Run w 1 ⟨M,h,b,i,z,j,d,n,x,r,s,u,v,y⟩ 1
        ⟨N,h,b,i,z,j+R.length,d,0,a,r+R.length,s+R.sum,u,v,y'⟩ t := by
  induction k generalizing M n j r s x y with
  | zero =>
    have hn' : n = 0 := by rw [pow_zero] at hn; omega
    subst n
    exact ⟨M,x,0,y,⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩,le_rfl,.refl _⟩
  | succ k ih =>
    by_cases zero : n = 0
    · subst n
      rw [unpack_zero]
      exact ⟨M,x,0,y,⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩,Nat.zero_le _,.refl _⟩
    rw [pow_succ] at hn
    have q : n/2 < 2^k := by omega
    let bank : Bank := ⟨M,h,b,i,z,j,d,n,x,r,s,u,v,y⟩
    have hp : 0 < bank.n := Nat.pos_of_ne_zero zero
    rw [unpack]
    by_cases e : n%2 = 0
    · have lo := zeroBit bank hp hf e (hs.of_le (by change x+1 ≤ _; omega))
      obtain ⟨N,a,t,y',hw,ht,go⟩ := ih (M := M) (n := n/2) (x := x+1)
        (r := r) (j := j) (s := s) (y := n%2) q (hf.of_le (by omega))
        (hj.of_le (by omega)) (hr.of_le (by omega)) (hs.of_le (by omega))
      simp only [if_pos e,emit_bump]
      exact ⟨N,a,6+t,y',hw,by omega,lo.trans go⟩
    · have hi := oneBit bank hp hf e (hj.of_le (by change j+1 ≤ _; omega))
        (hr.of_le (by change r+1 ≤ _; omega)) (hs.of_le (by change s+x ≤ _; omega))
      obtain ⟨N,a,t,y',hw,ht,go⟩ := ih (M := Function.update M j x) (n := n/2) (x := d)
        (j := j+1) (r := r+1) (s := s+x) (y := n%2) q (hf.of_le (by omega))
        (hj.of_le (by omega)) (hr.of_le (by omega)) (hs.of_le (by omega))
      simp only [if_neg e,emit_zero,List.length_cons,List.sum_cons]
      refine ⟨N,a,10+t,y',(emitted M j x).append hw,by omega,?_⟩
      rw [show ∀ y, j+(y+1) = j+1+y by intro; omega,
        show ∀ y, r+(y+1) = r+1+y by intro; omega,← add_assoc s]
      exact hi.trans go

private theorem stopped (a : Bank) (hn : a.n = 0) :
    Next w program (a.atPC 1) (a.atPC 13) := by
  unfold Next
  rw [step_branch (c := .eq 9 0) (t := 13) rfl,
    if_pos (show (Cond.eq 9 0).Holds (a.atPC 1).data from hn)]
  rfl

set_option maxHeartbeats 400000 in
theorem switch (a : Bank) (hn : a.n = 0) (hd : a.d = 1) (hi : Fits w (a.i+1)) :
    Run w 1 a 1 ⟨a.mem,a.h,a.b,a.i+1,a.z,a.z,0,a.mem (a.i+1),0,0,0,a.r,a.s,a.bit⟩ 12 := by
  let b := {a with count := a.r}
  let c := {b with total := a.s}
  let d := {c with i := a.i+1}
  let e := {d with j := a.z}
  let f := {e with d := 0}
  let g := {f with x := 0}
  let h := {g with r := 0}
  let l := {h with s := 0}
  have test : Next w program (a.atPC 13) (a.atPC 14) := by
    unfold Next
    rw [step_branch (c := .eq 8 0) (t := 23) rfl,
      if_neg (show ¬(Cond.eq 8 0).Holds (a.atPC 13).data from show a.d ≠ 0 by omega)]
    rfl
  have a₁ : Next w program (a.atPC 14) (b.atPC 15) :=
    step_op (s := a.atPC 14) (o := .copy 13 11) rfl (congrArg some (set_count a _))
  have a₂ : Next w program (b.atPC 15) (c.atPC 16) :=
    step_op (s := b.atPC 15) (o := .copy 14 12) rfl (congrArg some (set_total b _))
  have a₃ : Next w program (c.atPC 16) (d.atPC 17) := by
    refine step_op (s := c.atPC 16) (o := .bin .add 5 5 1) rfl ?_
    change c.data.put w 5 (a.i+1) = _
    rw [Data.put_of_fits hi,set_i]
  have a₄ : Next w program (d.atPC 17) (e.atPC 18) :=
    step_op (s := d.atPC 17) (o := .copy 7 6) rfl (congrArg some (set_j d _))
  have a₅ : Next w program (e.atPC 18) (f.atPC 19) :=
    step_op (s := e.atPC 18) (o := .copy 8 0) rfl (congrArg some (set_d e _))
  have a₆ : Next w program (f.atPC 19) (g.atPC 20) :=
    step_op (s := f.atPC 19) (o := .copy 10 0) rfl (congrArg some (set_x f _))
  have a₇ : Next w program (g.atPC 20) (h.atPC 21) :=
    step_op (s := g.atPC 20) (o := .copy 11 0) rfl (congrArg some (set_r g _))
  have a₈ : Next w program (h.atPC 21) (l.atPC 22) :=
    step_op (s := h.atPC 21) (o := .copy 12 0) rfl (congrArg some (set_s h _))
  have a₉ : Next w program (l.atPC 22) (l.atPC 0) :=
    step_jump (s := l.atPC 22) (t := 0) rfl
  exact .head _ _ _ _ (stopped a hn) (.head _ _ _ _ test (.head _ _ _ _ a₁
    (.head _ _ _ _ a₂ (.head _ _ _ _ a₃ (.head _ _ _ _ a₄ (.head _ _ _ _ a₅
      (.head _ _ _ _ a₆ (.head _ _ _ _ a₇ (.head _ _ _ _ a₈
        (.head _ _ _ _ a₉ (load l)))))))))))

def Bank.ok (a : Bank) : Bool := decide (a.total = a.h ∧ a.r = a.count ∧ a.s ≤ a.b)

theorem verify (a : Bank) (hn : a.n = 0) (hd : a.d = 0) :
    ∃ p t, t ≤ 5 ∧ Run w 1 a p a t ∧ step w program (a.atPC p) = .halt a.ok.toNat := by
  have changeMode : Next w program (a.atPC 13) (a.atPC 23) := by
    unfold Next
    rw [step_branch (c := .eq 8 0) (t := 23) rfl,
      if_pos (show (Cond.eq 8 0).Holds (a.atPC 13).data from hd)]
    rfl
  have p : Run w 1 a 23 a 2 := .head _ _ _ _ (stopped a hn)
    (.single changeMode)
  by_cases hw : a.total = a.h
  case neg =>
    have bad : Next w program (a.atPC 23) (a.atPC 24) := by
      unfold Next
      rw [step_branch (c := .eq 14 3) (t := 25) rfl,
        if_neg (show ¬(Cond.eq 14 3).Holds (a.atPC 23).data from hw)]
      rfl
    refine ⟨24,3,by decide,p.trans (.single bad),?_⟩
    simp only [Bank.ok,hw,false_and,decide_false]
    exact step_halt (i := 0) rfl
  have one : Next w program (a.atPC 23) (a.atPC 25) := by
    unfold Next
    rw [step_branch (c := .eq 14 3) (t := 25) rfl,
      if_pos (show (Cond.eq 14 3).Holds (a.atPC 23).data from hw)]
    rfl
  have q := p.trans (.single one)
  by_cases hl : a.r = a.count
  case neg =>
    have bad : Next w program (a.atPC 25) (a.atPC 26) := by
      unfold Next
      rw [step_branch (c := .eq 11 13) (t := 27) rfl,
        if_neg (show ¬(Cond.eq 11 13).Holds (a.atPC 25).data from hl)]
      rfl
    refine ⟨26,4,by decide,q.trans (.single bad),?_⟩
    simp only [Bank.ok,hl,false_and,and_false,decide_false]
    exact step_halt (i := 0) rfl
  have two : Next w program (a.atPC 25) (a.atPC 27) := by
    unfold Next
    rw [step_branch (c := .eq 11 13) (t := 27) rfl,
      if_pos (show (Cond.eq 11 13).Holds (a.atPC 25).data from hl)]
    rfl
  have r := q.trans (.single two)
  by_cases ht : a.s ≤ a.b
  · have good : Next w program (a.atPC 27) (a.atPC 28) := by
      unfold Next
      rw [step_branch (c := .lt 4 12) (t := 24) rfl,
        if_neg (show ¬(Cond.lt 4 12).Holds (a.atPC 27).data from not_lt.mpr ht)]
      rfl
    refine ⟨28,5,by decide,r.trans (.single good),?_⟩
    simp only [Bank.ok,hw,hl,ht,true_and,decide_true]
    exact step_halt (i := 1) rfl
  have bad : Next w program (a.atPC 27) (a.atPC 24) := by
    unfold Next
    rw [step_branch (c := .lt 4 12) (t := 24) rfl,
      if_pos (show (Cond.lt 4 12).Holds (a.atPC 27).data from lt_of_not_ge ht)]
    rfl
  refine ⟨24,5,by decide,r.trans (.single bad),?_⟩
  simp only [Bank.ok,ht,and_false,decide_false]
  exact step_halt (i := 0) rfl

end DFVS.Flat.FieldScan
