import RowTotal

/-! # Linking constant instruction blocks with disjoint register banks

A relocation embeds a smaller register bank in a larger one, keeps
the other registers constant and shifts every instruction address
by a fixed amount. A block may replace the halt instructions.
-/
namespace DFVS.Flat.Relocate
open Cslib.WordRAM

abbrev Code (n : ℕ) := Program .standard n
abbrev Cmd (n : ℕ) := Instr .standard n
abbrev Reg (n : ℕ) := Fin n → ℕ

variable {n m r u w b t : ℕ}

structure Emb (n r : ℕ) where
  idx : Fin n → Fin r
  pack : Reg n → Reg r
  get : ∀ x i, pack x (idx i) = x i
  set : ∀ x i a, Function.update (pack x) (idx i) a = pack (Function.update x i a)

def left (n : ℕ) (z : Reg m) : Emb n (n+m) where
  idx := Fin.castAdd m
  pack x := Fin.append x z
  get x i := Fin.append_left x z i
  set x i a := by
    funext j
    induction j using Fin.addCases with
    | left j =>
      by_cases h : j = i
      · subst j; simp
      simp [h]
    | right j =>
      have h : Fin.natAdd n j ≠ Fin.castAdd m i := by
        intro e
        have h := congrArg Fin.val e
        simp at h
        omega
      simp [Function.update_of_ne h]

def right (m : ℕ) (z : Reg n) : Emb m (n+m) where
  idx := Fin.natAdd n
  pack := Fin.append z
  get x i := Fin.append_right z x i
  set x i a := by
    funext j
    induction j using Fin.addCases with
    | left j =>
      have h : Fin.castAdd m j ≠ Fin.natAdd n i := by
        intro e
        have h := congrArg Fin.val e
        simp at h
        omega
      simp [Function.update_of_ne h]
    | right j =>
      by_cases h : j = i
      · subst j; simp
      simp [h]

def data (a : Emb n r) (x : Data n) : Data r := ⟨a.pack x.regs,x.mem⟩
def state (a : Emb n r) (b : ℕ) (s : State n) : State r := ⟨b+s.pc,data a s.data⟩

def op (idx : Fin n → Fin r) : Op .standard n → Op .standard r
  | .const d v => .const (idx d) v
  | .copy d s => .copy (idx d) (idx s)
  | .alu f d args => .alu f (idx d) (idx ∘ args)
  | .load d i => .load (idx d) (idx i)
  | .store i s => .store (idx i) (idx s)

def test (idx : Fin n → Fin r) : Cond n → Cond r
  | .lt i j => .lt (idx i) (idx j)
  | .eq i j => .eq (idx i) (idx j)

def instr (idx : Fin n → Fin r) (b : ℕ) (exit : Fin n → Cmd r) : Cmd n → Cmd r
  | .op f => .op (op idx f)
  | .jump i => .jump (b+i)
  | .branch c i => .branch (test idx c) (b+i)
  | .halt i => exit i
  | .rand i j => .rand (idx i) (idx j)

theorem read (a : Emb n r) (x : Data n) (i : Fin n) :
    (data a x).regs (a.idx i) = x.regs i := a.get _ _

theorem put (a : Emb n r) (x : Data n) (i : Fin n) (v : ℕ) :
    (data a x).set (a.idx i) v = data a (x.set i v) :=
  Data.ext (a.set ..) rfl

theorem eval (a : Emb n r) {f : Op .standard n} {x y : Data n}
    (h : f.eval w x = some y) : (op a.idx f).eval w (data a x) = some (data a y) := by
  cases f with
  | const d v =>
    obtain ⟨hf,rfl⟩ := Data.put_eq_some.mp h
    rw [op,Op.eval_const,Data.put_of_fits hf,put]
  | copy d s =>
    rw [Op.eval_copy,Option.some.injEq] at h
    rw [← h,op,Op.eval_copy,read,put]
  | alu f d args =>
    obtain ⟨v,hv,hf,rfl⟩ := Op.eval_alu_eq_some.mp h
    rw [op,Op.eval_alu_eq_some]
    refine ⟨v,?_,hf,put ..⟩
    have e : (data a x).regs ∘ (a.idx ∘ args) = x.regs ∘ args := funext fun i => read _ _ _
    rw [e,hv]
  | load d i =>
    rw [Op.eval_load,Option.some.injEq] at h
    rw [← h,op,Op.eval_load,read,put]; rfl
  | store i s =>
    rw [Op.eval_store,Option.some.injEq] at h
    rw [← h,op,Op.eval_store,read,read]; rfl

theorem holds (a : Emb n r) (c : Cond n) (x : Data n) :
    (test a.idx c).Holds (data a x) ↔ c.Holds x := by
  cases c <;> simp only [test,Cond.Holds,read]

variable {P : Code n} {Q : Code r} {s y : State n} {exit : Fin n → Cmd r}

theorem lift_next (a : Emb n r) (exit : Fin n → Cmd r)
    (lookup : ∀ f, P[s.pc]? = some f → Q[b+s.pc]? = some (instr a.idx b exit f))
    (go : Next w P s y) : Next w Q (state a b s) (state a b y) := by
  unfold Next step at go ⊢
  cases he : P[s.pc]? with
  | none => simp [he] at go
  | some f =>
    have hw := lookup f he
    cases f with
    | op k =>
      cases hx : k.eval w s.data with
      | none => simp [he,hx] at go
      | some x =>
        simp only [he,hx,Outcome.next.injEq] at go
        rw [← go]
        simp only [state,hw,instr,eval a hx,add_assoc]
    | jump i =>
      simp only [he,Outcome.next.injEq] at go
      rw [← go]; simp only [state,hw,instr]
    | branch c i =>
      simp only [he,Outcome.next.injEq] at go
      rw [← go]
      simp only [state,hw,instr,holds]
      split <;> simp [add_assoc]
    | halt i => simp [he] at go
    | rand i j => simp [he] at go

def At (Q : Code r) (b : ℕ) (A : Code r) : Prop :=
  ∀ i f, A[i]? = some f → Q[b+i]? = some f

theorem At.self (A : Code r) : At A 0 A := by simp [At]

theorem At.first (A B : Code r) : At (A++B) 0 A := by
  intro i f h
  rw [zero_add,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose,h]

theorem At.second (A B : Code r) : At (A++B) A.length B := by
  intro i f h
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,h]

theorem At.trans {A B : Code r} (a : At Q b A) (c : At A u B) : At Q (b+u) B := by
  intro i f h
  rw [add_assoc]
  exact a _ _ (c _ _ h)

theorem At.prefix {A B : Code r} (a : At Q b (A++B)) : At Q b A :=
  a.trans (At.first _ _)

theorem At.suffix {A B : Code r} (a : At Q b (A++B)) : At Q (b+A.length) B :=
  a.trans (At.second _ _)

theorem lift_run (a : Emb n r) (place : At Q b (P.map (instr a.idx b exit)))
    (go : Runs w P s y t) : Runs w Q (state a b s) (state a b y) t := by
  induction go with
  | refl => exact .refl _
  | tail y z t _ h ih =>
    refine .tail _ _ _ _ ih ?_
    exact lift_next a exit (fun f e => place _ _ (by rw [List.getElem?_map,e]; rfl)) h

theorem exit_code {v : ℕ} (done : step w P s = .halt v) :
    ∃ i, P[s.pc]? = some (.halt i) ∧ s.data.regs i = v := by
  unfold step at done
  cases he : P[s.pc]? with
  | none => simp [he] at done
  | some f =>
    cases f <;> simp [he] at done
    · split at done <;> contradiction
    · exact ⟨_,rfl,done⟩

end DFVS.Flat.Relocate
