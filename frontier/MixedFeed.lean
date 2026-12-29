import MixedCall

/-!
# Receiving the maxima of a mixed-radix counter

A port supplies one maximum in register 3 per visit to instruction 1.
The copy and the counter then work on two disjoint contiguous rows.
-/
namespace DFVS.Flat.MixedFeed
open Cslib.WordRAM
open Induce (Mem Writes)
open Slots (Words WritesIn)

def program : Program .standard 4 := [
  .branch (.eq 1 2) 4, .op (.store 1 3), .op (.bin .add 1 1 0), .jump 0, .halt 1]

theorem fixed : program.length = 5 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def regs (M : Mem) (i e x : ℕ) : Data 4 := ⟨![1,i,e,x],M⟩

inductive Trace (w : ℕ) : Data 4 → List ℕ → Mem → ℕ → Prop where
  | done {s : Data 4} (halt : run w program 2 ⟨0,s⟩ = some (s.regs 1,2)) :
      Trace w s [] s.mem 2
  | more {s z : Data 4} {x : ℕ} {R : List ℕ} {N : Mem} {t : ℕ}
      (step : Next w program ⟨0,s⟩ ⟨1,s⟩)
      (fits : Fits w x)
      (go : Runs w program ⟨1,s.set 3 x⟩ ⟨0,z⟩ 3)
      (tail : Trace w z R N t) : Trace w s (x::R) N (4+t)

variable {w i d e x y hi : ℕ} {M N P : Mem} {R : List ℕ} {A : Type}

private theorem more (lt : i < e) (hf : Fits w e) :
    Next w program ⟨0,regs M i e x⟩ ⟨1,regs M i e x⟩ ∧
    Runs w program ⟨1,(regs M i e x).set 3 y⟩
      ⟨0,regs (Function.update M i y) (i+1) e y⟩ 3 := by
  constructor
  · unfold Next
    rw [step_branch (c := .eq 1 2) (t := 4) rfl,
      if_neg (show ¬(Cond.eq 1 2).Holds (regs M i e x) from lt.ne)]
  have h : (regs M i e x).set 3 y = regs M i e y := by
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  rw [h]
  let z := regs (Function.update M i y) i e y
  have a : Next w program ⟨1,regs M i e y⟩ ⟨2,z⟩ :=
    step_op (s := ⟨1,regs M i e y⟩) (o := .store 1 3) rfl rfl
  have b : Next w program ⟨2,z⟩ ⟨3,regs (Function.update M i y) (i+1) e y⟩ := by
    refine step_op (s := ⟨2,z⟩) (o := .bin .add 1 1 0) rfl ?_
    change z.put w 1 (i+1) = _
    rw [Data.put_of_fits (hf.of_le lt)]
    refine congrArg some (Data.ext ?_ rfl)
    funext r; fin_cases r <;> rfl
  exact .head _ _ _ _ a (.head _ _ _ _ b (.single (step_jump (t := 0) rfl)))

private theorem scan (hm : Words w M) (hf : Fits w e) (len : i+R.length = e)
    (hv : ∀ x ∈ R, Fits w x) (x : ℕ) :
    ∃ N, Trace w (regs M i e x) R N (4*R.length+2) ∧
      Writes M i R N ∧ Words w N := by
  induction R generalizing M i x with
  | nil =>
    have he : i = e := len
    subst i
    have stop : Next w program ⟨0,regs M e e x⟩ ⟨4,regs M e e x⟩ := by
      unfold Next
      rw [step_branch (c := .eq 1 2) (t := 4) rfl,
        if_pos (show (Cond.eq 1 2).Holds (regs M e e x) from rfl)]
    have done := Executes.halt (step_halt (s := ⟨4,regs M e e x⟩) (w := w)
      (p := program) (i := 1) rfl)
    exact ⟨M,.done (Executes.head stop done).run_eq,
      ⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩,hm⟩
  | cons y R ih =>
    have hy := hv y List.mem_cons_self
    rw [List.length_cons] at len ⊢
    have a := more (M := M) (i := i) (x := x) (y := y) (by omega) hf
    let U := Function.update M i y
    have wu : Words w U := by
      intro z
      by_cases hz : z = i
      · subst z; simpa [U] using hy
      rw [show U z = M z from Function.update_of_ne hz _ _]
      exact hm _
    obtain ⟨N,t,b,wn⟩ := ih (i := i+1) wu (by omega)
      (fun z hz => hv z (List.mem_cons_of_mem _ hz)) y
    have wr : Writes M i [y] U := by
      constructor
      · exact Block.holdsList_cons_iff.mpr ⟨Function.update_self ..,Block.holdsList_nil _ _⟩
      intro z hz
      rw [List.length_singleton] at hz
      exact Function.update_of_ne (by omega) _ _
    rw [show 4*(R.length+1)+2 = 4+(4*R.length+2) by omega]
    exact ⟨N,.more a.1 hy a.2 t,wr.append b,wn⟩

structure Loaded (w i : ℕ) (M N : Mem) (R : List ℕ) : Prop where
  initial : (regs M i (i+R.length) 0).Bounded w
  trace : Trace w (regs M i (i+R.length) 0) R N (4*R.length+2)
  writes : Writes M i R N
  words : Words w N

theorem load (hm : Words w M) (ho : Fits w 1) (hf : Fits w (i+R.length))
    (hv : ∀ x ∈ R, Fits w x) : ∃ N, Loaded w i M N R := by
  obtain ⟨N,t,b,wn⟩ := scan hm hf rfl hv 0
  refine ⟨N,⟨?_,hm⟩,t,b,wn⟩
  intro r
  have hi := hf.of_le (Nat.le_add_right i R.length)
  fin_cases r <;> first | exact fits_zero w | exact ho | exact hi | exact hf

def cost (R : List ℕ) := 4*R.length+2 + Mixed.cost R

structure Done (w i d hi : ℕ) (enc : A → List ℕ) (act : Mem → Mem → A → Prop)
    (M N : Mem) (R : List ℕ) (xs : List A) : Prop where
  words : Words w N
  frame : WritesIn M N i hi
  trace : ∃ P, Loaded w i M P R ∧ Mixed.Called w i d hi enc act P N R xs

theorem execute {enc : A → List ℕ} {act : Mem → Mem → A → Prop}
    (hm : Words w M) (ho : Fits w 1) (hf : Fits w (d+R.length))
    (sep : i+R.length ≤ d) (hv : ∀ x ∈ R, Fits w x)
    (hb : d+R.length ≤ hi)
    (hcall : ∀ M a, Words w M → Block.HoldsList d (enc a) M →
      ∃ N, act M N a ∧ Words w N ∧ WritesIn M N (d+R.length) hi)
    (xs : List A) (hl : xs.map enc = Mixed.vectors R) :
    ∃ N, Done w i d hi enc act M N R xs := by
  obtain ⟨P,feed⟩ := load hm ho (i := i) (hf.of_le (by omega)) hv
  obtain ⟨N,run⟩ := Mixed.invoke feed.words ho hf sep feed.writes.held hb hcall xs hl
  refine ⟨N,run.words,?_,P,feed,run⟩
  intro z hz
  exact (run.frame z (by omega)).trans (feed.writes.away z (by omega))

end DFVS.Flat.MixedFeed
