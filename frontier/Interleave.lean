import SubsetLoop

/-!
# Interleaving the subset counter with calls that write to memory

At PC 0 a call sees the current mask at the inherited keys. The call
returns with the registers unchanged, but may have changed scratch
memory. In particular, later calls can read what earlier calls wrote.
The clock on Trace counts the instructions of the counter itself.
-/
namespace DFVS.Flat.Interleave
open Cslib.WordRAM
open Induce (Mem)
open Slots (BankAt WritesIn width)
open Indexed (Code Mask)
open SubsetLoop (atPC program entry time)

variable {V A : Type} {q e j : ℕ} {M N : Mem} {key : V → ℕ}
  {f : A → Mask V → Code A} {act : Mem → Mem → A → Mask V → Prop}
  {x : Mask V} {a b : A} {L : List V} {xs : List (Mask V)}

/-- A visit performs the specified action at PC 0 before executing
the counter reset. Raises and lowers execute the actual instructions.
The accumulator is a logical index, independent of the seven registers. -/
inductive Trace (q : ℕ) (key : V → ℕ) (f : A → Mask V → Code A)
    (act : Mem → Mem → A → Mask V → Prop) :
    State 7 → State 7 → A → A → List (Mask V) → ℕ → Prop where
  | visit {M N : Mem} {e j c d : ℕ} {x : Mask V} {a : A}
      (read : BankAt M key x 0) (call : act M N a x)
      (reset : Next (width q) program (atPC 0 N (4*q) e j c d) (atPC 1 N (4*q) e e c d)) :
      Trace q key f act (atPC 0 M (4*q) e j c d) (atPC 1 N (4*q) e e c d)
        a (f a x).val [x] 1
  | raise {M : Mem} {e j c d u : ℕ} {a : A} (index : u < q)
      (run : Runs (width q) program (atPC 1 M (4*q) e (j+1) c d)
        (atPC 0 (Function.update M u 1) (4*q) e j u 0) 7) :
      Trace q key f act (atPC 1 M (4*q) e (j+1) c d)
        (atPC 0 (Function.update M u 1) (4*q) e j u 0) a a [] 7
  | lower {M : Mem} {e j c d u : ℕ} {a : A} (index : u < q)
      (run : Runs (width q) program (atPC 1 M (4*q) e (j+1) c d)
        (atPC 1 (Function.update M u 0) (4*q) e j u 1) 7) :
      Trace q key f act (atPC 1 M (4*q) e (j+1) c d)
        (atPC 1 (Function.update M u 0) (4*q) e j u 1) a a [] 7
  | seq {s t u : State 7} {a b c : A} {xs ys : List (Mask V)} {n m : ℕ}
      (left : Trace q key f act s t a b xs n)
      (right : Trace q key f act t u b c ys m) :
      Trace q key f act s u a c (xs++ys) (n+m)

theorem Trace.fold {s t : State 7} {n : ℕ} (r : Trace q key f act s t a b xs n) :
    b = xs.foldl (fun z y => (f z y).val) a := by
  induction r with
  | visit | raise | lower => rfl
  | seq _ _ left right => rw [List.foldl_append,← left,right]

/-- Registers are passed through the call unchanged, so a call that
returns bounded memory preserves boundedness of the counter state. -/
theorem Trace.bounded {s t : State 7} {n : ℕ} (r : Trace q key f act s t a b xs n)
    (hs : s.data.Bounded (width q))
    (call : ∀ M N a x, act M N a x → Slots.Words (width q) M → Slots.Words (width q) N) :
    t.data.Bounded (width q) := by
  induction r with
  | visit _ h next => exact next.bounded ⟨hs.1,call _ _ _ _ h hs.2⟩
  | raise _ run | lower _ run => exact run.bounded hs
  | seq _ _ left right => exact right (left hs)

variable [DecidableEq V]

/-- A complete counter trace and its two final instructions. -/
structure Complete (q : ℕ) (key : V → ℕ) (f : A → Mask V → Code A)
    (act : Mem → Mem → A → Mask V → Prop) (M N : Mem) (L : List V) (a : A) : Prop where
  trace : ∃ c d,
    Trace q key f act (entry M (4*q) L.length) (atPC 1 N (4*q) (4*q+L.length) (4*q) c d)
      a ((Indexed.Data.order L Indexed.zero).foldl (fun z y => (f z y).val) a)
      (Indexed.Data.order L Indexed.zero) (time L.length) ∧
    Next (width q) program (atPC 1 N (4*q) (4*q+L.length) (4*q) c d)
      (atPC 10 N (4*q) (4*q+L.length) (4*q) c d) ∧
    step (width q) program (atPC 10 N (4*q) (4*q+L.length) (4*q) c d) = .halt 1

theorem Complete.finish (h : Complete q key f act M N L a) :
    ∃ c d, run (width q) program 2 (atPC 1 N (4*q) (4*q+L.length) (4*q) c d) =
      some (1,2) := by
  obtain ⟨c,d,_,stop,halt⟩ := h.trace
  exact ⟨c,d,(Executes.of_runs (.single stop) (Executes.halt halt)).run_eq⟩

/-- Enter the suffix at PC 0, with no restriction on the previous
cursor. At the end the carry has returned to the start of that suffix.
All changes outside the call's scratch interval have been undone. -/
theorem loop (Safe : Mem → Prop)
    (stable : ∀ M u b, Safe M → u < q → (b = 0 ∨ b = 1) → Safe (Function.update M u b))
    (hcall : ∀ a M x, Safe M → BankAt M key x 0 →
      ∃ N, act M N a x ∧ Safe N ∧ WritesIn M N (5*q) (6*q))
    (hk : Keys.Names key q) (lo : 4*q ≤ j) (hi : e ≤ 5*q)
    (len : j+L.length = e) (hf : Fits (width q) e)
    (hr : Block.HoldsList j (L.map key) M) (hb : BankAt M key x 0)
    (hz : ∀ v ∈ L, x v = false) (hn : L.Nodup) (hs : Safe M)
    (a : A) (cursor c d : ℕ) :
    ∃ N c' d', Trace q key f act (atPC 0 M (4*q) e cursor c d)
        (atPC 1 N (4*q) e j c' d') a
        ((Indexed.Data.order L x).foldl (fun z y => (f z y).val) a)
        (Indexed.Data.order L x) (time L.length) ∧
      Safe N ∧ WritesIn M N (5*q) (6*q) := by
  induction L generalizing M x j a cursor c d with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst j
    obtain ⟨N,call,safe,frame⟩ := hcall a M x hs hb
    exact ⟨N,c,d,Trace.visit hb call SubsetLoop.reset,safe,frame⟩
  | cons v vs ih =>
    have hv := hk.lt v
    obtain ⟨head,tail⟩ := Block.holdsList_cons_iff.mp hr
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hn
    obtain ⟨zv,zt⟩ := List.forall_mem_cons.mp hz
    have h₀ : M (key v) = 0 := by simpa [zv] using hb v
    have h₁ : j+1+vs.length = e := by simp only [List.length_cons] at len; omega
    have fj : Fits (width q) j := hf.of_le (by omega)
    obtain ⟨P,c₁,d₁,left,sp,lp⟩ := ih (j := j+1) (by omega) h₁ tail hb zt nd hs a cursor c d
    have p₀ : P (key v) = 0 := (lp _ (.inl (by omega))).trans h₀
    have pj : P j = key v := (lp _ (.inl (by omega))).trans head
    have bp : BankAt P key x 0 := hb.frame hk.lt (lp.keep (.inl (by omega)))
    let U := Function.update P (key v) 1
    let y := Indexed.cup (Indexed.single v) x
    have su : Safe U := stable P _ 1 sp hv (.inr rfl)
    have bu : BankAt U key y 0 := by
      intro u
      by_cases h : u = v
      · subst u; simp [U,y,Indexed.cup,Indexed.single]
      · simp [U,Function.update_of_ne (hk.inj.ne h),y,Indexed.cup,Indexed.single,h]
        exact bp u
    have zu : ∀ u ∈ vs, y u = false := by
      intro u hu
      have ne : u ≠ v := by rintro rfl; contradiction
      simp [y,Indexed.cup,Indexed.single,ne,zt u hu]
    have tu : Block.HoldsList (j+1) (vs.map key) U := by
      apply tail.frame
      intro z below above
      rw [List.length_map] at above
      exact (Function.update_of_ne (by omega : z ≠ key v) 1 P).trans (lp _ (.inl (by omega)))
    let mid := (Indexed.Data.order vs x).foldl (fun z y => (f z y).val) a
    obtain ⟨T,c₂,d₂,right,st,rt⟩ := ih (j := j+1) (by omega) h₁ tu bu zu nd su mid j (key v) 0
    have tj : T j = key v := by
      rw [rt j (.inl (by omega)),show U j = P j from Function.update_of_ne (by omega) _ _,pj]
    have t₁ : T (key v) = 1 := (rt _ (.inl (by omega))).trans (Function.update_self _ _ _)
    let N := Function.update T (key v) 0
    have restore : WritesIn M N (5*q) (6*q) := by
      intro z h
      by_cases eq : z = key v
      · subst z; exact (Function.update_self ..).trans h₀.symm
      rw [show N z = T z from Function.update_of_ne eq _ _,rt z h,
        show U z = P z from Function.update_of_ne eq _ _,lp z h]
    refine ⟨N,key v,1,?_,stable T _ 0 st hv (.inl rfl),restore⟩
    have l := left.seq (.raise hv (SubsetLoop.up lo fj pj p₀))
    have r := right.seq (.lower hv (SubsetLoop.down lo fj tj t₁))
    simpa only [List.append_nil,Indexed.Data.order,List.length_cons,time,y,mid,
      List.foldl_append] using l.seq r

theorem execute (Safe : Mem → Prop)
    (stable : ∀ M u b, Safe M → u < q → (b = 0 ∨ b = 1) → Safe (Function.update M u b))
    (hcall : ∀ a M x, Safe M → BankAt M key x 0 →
      ∃ N, act M N a x ∧ Safe N ∧ WritesIn M N (5*q) (6*q))
    (hn : L.Nodup) (hk : Keys.Names key q) (_hq : 0 < q) (hl : L.length ≤ q)
    (hf : Fits (width q) (4*q+L.length))
    (hr : Block.HoldsList (4*q) (L.map key) M)
    (hb : BankAt M key Indexed.zero 0) (hs : Safe M) (a : A) :
    ∃ N, Complete q key f act M N L a ∧ Safe N ∧ WritesIn M N (5*q) (6*q) := by
  obtain ⟨N,c,d,go,safe,frame⟩ := loop (f := f) Safe stable hcall hk le_rfl
    (by omega) rfl hf hr hb (fun _ _ => rfl) hn hs a (4*q) 0 0
  refine ⟨N,⟨c,d,go,?_,?_⟩,safe,frame⟩
  · unfold Next
    rw [step_branch (c := .eq 4 2) (t := 10) rfl,if_pos
      (show (Cond.eq 4 2).Holds (atPC 1 N (4*q) (4*q+L.length) (4*q) c d).data from rfl)]
    rfl
  exact step_halt (s := atPC 10 N (4*q) (4*q+L.length) (4*q) c d) (i := 1) rfl

end DFVS.Flat.Interleave
