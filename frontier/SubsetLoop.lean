import Slots

/-!
# In-place enumeration of intersection guesses

The last key changes fastest. Revisiting position zero presents a mask
to the indexed accumulator. The RAM code has no register for the number
of masks and restores the previous contents on the last carry.
-/
namespace DFVS.Flat.SubsetLoop
open Cslib.WordRAM
open Relation.RelatesInSteps
open Induce (Mem)
open Slots (BankAt Words)

def program : Program .standard 7 := [
  .op (.copy 4 3), .branch (.eq 4 2) 10,
  .op (.bin .sub 4 4 1), .op (.load 5 4), .op (.load 6 5),
  .branch (.eq 6 0) 8, .op (.store 5 0), .jump 1,
  .op (.store 5 1), .jump 0, .halt 1]

theorem fixed : program.length = 11 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def regs (M : Mem) (i e j x y : ℕ) : Data 7 := ⟨![0,1,i,e,j,x,y],M⟩
def atPC (pc : ℕ) (M : Mem) (i e j x y : ℕ) : State 7 := ⟨pc,regs M i e j x y⟩

variable {w i e j a b u : ℕ} {M N : Mem}

private theorem set4 (v : ℕ) :
    (regs M i e j a b).set 4 v = regs M i e v a b := by
  apply Data.ext
  · funext r; fin_cases r <;> rfl
  rfl

private theorem set5 (v : ℕ) :
    (regs M i e j a b).set 5 v = regs M i e j v b := by
  apply Data.ext
  · funext r; fin_cases r <;> rfl
  rfl

private theorem set6 (v : ℕ) :
    (regs M i e j a b).set 6 v = regs M i e j a v := by
  apply Data.ext
  · funext r; fin_cases r <;> rfl
  rfl

theorem reset :
    Next w program (atPC 0 M i e j a b) (atPC 1 M i e e a b) := by
  unfold Next
  refine step_op (o := .copy 4 3) rfl ?_
  exact congrArg some (set4 _)

private theorem scan (hj : i ≤ j) (hf : Fits w j) (hk : M j = u) :
    Runs w program (atPC 1 M i e (j+1) a b) (atPC 5 M i e j u (M u)) 4 := by
  refine head _ (atPC 2 M i e (j+1) a b) _ _ ?_ ?_
  · unfold Next
    rw [step_branch (s := atPC 1 M i e (j+1) a b) (c := .eq 4 2) (t := 10) rfl,
      if_neg (show ¬ (Cond.eq 4 2).Holds (atPC 1 M i e (j+1) a b).data from
        show j+1 ≠ i by omega)]
    rfl
  refine head _ (atPC 3 M i e j a b) _ _ ?_ ?_
  · unfold Next
    refine step_op (o := .bin .sub 4 4 1) rfl ?_
    change (regs M i e (j+1) a b).put w 4 (j+1-1) = _
    rw [Nat.add_sub_cancel,Data.put_of_fits hf,set4]
  refine head _ (atPC 4 M i e j u b) _ _ ?_ ?_
  · unfold Next
    refine step_op (o := .load 5 4) rfl ?_
    change some ((regs M i e j a b).set 5 (M j)) = _
    rw [hk,set5]
  refine head _ _ _ _ ?_ (.refl _)
  unfold Next
  refine step_op (o := .load 6 5) rfl ?_
  exact congrArg some (set6 _)

theorem up (hj : i ≤ j) (hf : Fits w j) (hk : M j = u) (hz : M u = 0) :
    Runs w program (atPC 1 M i e (j+1) a b)
      (atPC 0 (Function.update M u 1) i e j u 0) 7 := by
  refine (scan hj hf hk).trans (m := 3) ?_
  rw [hz]
  refine head _ (atPC 8 M i e j u 0) _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 6 0) (t := 8) rfl,if_pos (show (Cond.eq 6 0).Holds (atPC 5 M i e j u 0).data from rfl)]
    rfl
  refine head _ (atPC 9 (Function.update M u 1) i e j u 0) _ _ ?_ ?_
  · exact step_op (o := .store 5 1) rfl rfl
  exact .single (step_jump (t := 0) rfl)

theorem down (hj : i ≤ j) (hf : Fits w j) (hk : M j = u) (hz : M u = 1) :
    Runs w program (atPC 1 M i e (j+1) a b)
      (atPC 1 (Function.update M u 0) i e j u 1) 7 := by
  refine (scan hj hf hk).trans (m := 3) ?_
  rw [hz]
  refine head _ (atPC 6 M i e j u 1) _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 6 0) (t := 8) rfl,if_neg (show ¬(Cond.eq 6 0).Holds
      (atPC 5 M i e j u 1).data from (by decide : (1:ℕ) ≠ 0))]
    rfl
  refine head _ (atPC 7 (Function.update M u 0) i e j u 1) _ _ ?_ ?_
  · exact step_op (o := .store 5 0) rfl rfl
  exact .single (step_jump (t := 1) rfl)

variable {V A : Type} {key : V → ℕ} {L : List V} {x : Indexed.Mask V}

/-- Every return to instruction zero contributes one observation. -/
inductive Walk (w : ℕ) (key : V → ℕ) :
    State 7 → State 7 → List (Indexed.Mask V) → ℕ → Prop where
  | visit {M : Mem} {i e j a b : ℕ} {x : Indexed.Mask V} (h : BankAt M key x 0) :
      Walk w key (atPC 0 M i e j a b) (atPC 1 M i e e a b) [x] 1
  | raise {M : Mem} {i e j a b u : ℕ} (hj : i ≤ j) (hf : Fits w j) (hk : M j = u)
      (hz : M u = 0) : Walk w key (atPC 1 M i e (j+1) a b)
        (atPC 0 (Function.update M u 1) i e j u 0) [] 7
  | lower {M : Mem} {i e j a b u : ℕ} (hj : i ≤ j) (hf : Fits w j) (hk : M j = u)
      (hz : M u = 1) : Walk w key (atPC 1 M i e (j+1) a b)
        (atPC 1 (Function.update M u 0) i e j u 1) [] 7
  | seq {s t u : State 7} {l r : List (Indexed.Mask V)} {p q : ℕ}
      (x : Walk w key s t l p) (y : Walk w key t u r q) : Walk w key s u (l++r) (p+q)

theorem Walk.runs {s t : State 7} {l : List (Indexed.Mask V)} {p : ℕ}
    (h : Walk w key s t l p) : Runs w program s t p := by
  induction h with
  | visit => exact .single reset
  | raise hj hf hk hz => exact up hj hf hk hz
  | lower hj hf hk hz => exact down hj hf hk hz
  | seq _ _ ih ig => exact ih.trans ig

def time : ℕ → ℕ
  | 0 => 1
  | m+1 => time m + 7 + (time m + 7)

theorem exact_time (m : ℕ) : time m + 14 = 15*2^m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [time,pow_succ]; omega

variable [DecidableEq V]

theorem loop (hk : ∀ v, key v < i) (hi : Function.Injective key)
    (lo : i ≤ j) (len : j+L.length=e) (hf : Fits w e)
    (hr : Block.HoldsList j (L.map key) M) (hb : BankAt M key x 0)
    (hz : ∀ v ∈ L, x v = false) (hn : L.Nodup) (cursor a b : ℕ) :
    ∃ c d, Walk w key (atPC 0 M i e cursor a b) (atPC 1 M i e j c d)
      (Indexed.Data.order L x) (time L.length) := by
  induction L generalizing x j M cursor a b with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst j
    exact ⟨_,_,Walk.visit hb⟩
  | cons v vs ih =>
    have hv := hk v
    obtain ⟨head,tail⟩ := Block.holdsList_cons_iff.mp hr
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hn
    obtain ⟨zv,zt⟩ := List.forall_mem_cons.mp hz
    have h₀ : M (key v) = 0 := by simpa [zv] using hb v
    have h₁ : j+1+vs.length = e := by simp only [List.length_cons] at len; omega
    have fj : Fits w j := hf.of_le (by omega)
    obtain ⟨c,d,left⟩ := ih (j := j+1) (by omega) h₁ tail hb zt nd cursor a b
    let U := Function.update M (key v) 1
    let y := Indexed.cup (Indexed.single v) x
    have bu : BankAt U key y 0 := by
      intro u
      by_cases h : u = v
      · subst u; simp [U,y,Indexed.cup,Indexed.single]
      · simp [U,Function.update_of_ne (hi.ne h),y,Indexed.cup,Indexed.single,h]
        exact hb u
    have zu : ∀ u ∈ vs, y u = false := by
      intro u hu
      have ne : u ≠ v := by rintro rfl; contradiction
      simp [y,Indexed.cup,Indexed.single,ne,zt u hu]
    have tu : Block.HoldsList (j+1) (vs.map key) U :=
      tail.frame (fun z l _ => Function.update_of_ne (by omega) _ _)
    obtain ⟨c',d',right⟩ := ih (j := j+1) (by omega) h₁ tu bu zu nd j (key v) 0
    have hj : U j = key v := by rw [show U j = M j from Function.update_of_ne (by omega) _ _,head]
    have hu : U (key v) = 1 := Function.update_self _ _ _
    have back : Function.update U (key v) 0 = M := by
      funext u
      by_cases hu : u = key v
      · subst u; simp [h₀]
      · simp [U,Function.update_of_ne hu]
    have l := left.seq (.raise lo fj head h₀)
    have r := right.seq (.lower lo fj hj hu)
    rw [back] at r
    refine ⟨key v,1,?_⟩
    simpa only [List.append_nil,Indexed.Data.order,List.length_cons,time,y] using l.seq r

def entry (M : Mem) (i m : ℕ) := atPC 0 M i (i+m) i 0 0

def cost (m : ℕ) := time m + 2

theorem cost_eq (m : ℕ) : cost m + 12 = 15*2^m := exact_time m

theorem bounded {t : State 7} {m p : ℕ} (hm : Words w M) (ho : Fits w 1)
    (he : Fits w (i+m)) (h : Runs w program (entry M i m) t p) :
    t.data.Bounded w := by
  apply h.bounded
  have hi := he.of_le (Nat.le_add_right _ _)
  refine ⟨?_,hm⟩
  intro r
  fin_cases r <;> first | exact fits_zero w | exact ho | exact hi | exact he

structure Enumeration (w i : ℕ) (M : Mem) (key : V → ℕ) (L : List V) : Prop where
  trace : ∃ a b, Walk w key (entry M i L.length) (atPC 1 M i (i+L.length) i a b)
    (Indexed.Data.order L Indexed.zero) (time L.length)
  done : ∃ a b, Runs w program (entry M i L.length)
    (atPC 10 M i (i+L.length) i a b) (time L.length+1)
  halt : run w program (cost L.length) (entry M i L.length) = some (1,cost L.length)

theorem enumerate (hk : ∀ v, key v < i) (hi : Function.Injective key)
    (hf : Fits w (i+L.length)) (hr : Block.HoldsList i (L.map key) M)
    (hb : BankAt M key Indexed.zero 0) (hn : L.Nodup) : Enumeration w i M key L := by
  obtain ⟨a,b,h⟩ := loop hk hi le_rfl rfl hf hr hb (fun _ _ => rfl) hn i 0 0
  have step' : Next w program (atPC 1 M i (i+L.length) i a b)
      (atPC 10 M i (i+L.length) i a b) := by
    unfold Next
    rw [step_branch (c := .eq 4 2) (t := 10) rfl,
      if_pos (show (Cond.eq 4 2).Holds (atPC 1 M i (i+L.length) i a b).data from rfl)]
    rfl
  have go := h.runs.trans (.single step')
  have hh : step w program (atPC 10 M i (i+L.length) i a b) = .halt 1 :=
    step_halt (s := atPC 10 M i (i+L.length) i a b) (i := 1) rfl
  exact ⟨⟨a,b,h⟩,⟨a,b,go⟩,(Executes.of_runs go (Executes.halt hh)).run_eq⟩

/-- Work of the indexed calls, evaluated at the successive accumulator values. -/
def body (f : A → Indexed.Mask V → Indexed.Code A) : A → List (Indexed.Mask V) → ℕ
  | _, [] => 0
  | a, x :: xs => (f a x).time + body f (f a x).val xs

omit [DecidableEq V] in
theorem body_append (f : A → Indexed.Mask V → Indexed.Code A) (a : A)
    (xs ys : List (Indexed.Mask V)) :
    body f a (xs++ys) = body f a xs +
      body f (xs.foldl (fun z x => (f z x).val) a) ys := by
  induction xs generalizing a with
  | nil => simp [body]
  | cons x xs ih => simp [body,ih,Nat.add_assoc]

omit [DecidableEq V] in
theorem body_pos (f : A → Indexed.Mask V → Indexed.Code A) (a : A)
    (xs : List (Indexed.Mask V)) : xs.length ≤ body f a xs := by
  induction xs generalizing a with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have h : 0 < (f a x).time := by
      cases f a x <;> simp [Indexed.Code.time,Indexed.Code.eval]
    have := ih (f a x).val
    rw [List.length_cons,body]
    omega

variable {d : Indexed.Data V}

theorem body_le (hd : d.Valid) (f : A → Indexed.Mask V → Indexed.Code A)
    (a : A) (L : List V) (x : Indexed.Mask V) :
    body f a (Indexed.Data.order L x) ≤ (d.enumSub f L x a).time := by
  induction L generalizing x a with
  | nil => simp [Indexed.Data.order,Indexed.Data.enumSub,body]
  | cons u us ih =>
    simp only [Indexed.Data.order,body_append,Indexed.Data.enumSub,Indexed.Code.time_bind,
      hd.materialize,hd.enumSub]
    have := ih a x
    have := ih ((Indexed.Data.order us x).foldl (fun z y => (f z y).val) a)
      (Indexed.cup (Indexed.single u) x)
    omega

theorem accumulate (hd : d.Valid) (W : Indexed.Mask V)
    (f : A → Indexed.Mask V → Indexed.Code A) (a : A) :
    (d.seq W).foldl (fun z y => (f z y).val) a = (d.subsets W f a).val ∧
    cost (d.vs.filter W).length + body f a (d.seq W) ≤ 16*(d.subsets W f a).time := by
  refine ⟨(hd.subsets W f a).symm,?_⟩
  have hp := body_pos f a (d.seq W)
  have ht := body_le hd f a (d.vs.filter W) Indexed.zero
  have he := cost_eq (d.vs.filter W).length
  simp only [Indexed.Data.seq,Indexed.Data.length_order,Indexed.Data.subsets,Indexed.Code.time_bind,
    Indexed.Data.val_list] at hp ⊢
  omega

end DFVS.Flat.SubsetLoop
