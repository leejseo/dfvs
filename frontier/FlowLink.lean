import Slots

/-!
# Adding both darts of each wire to the flow adjacency lists

One triple supplies both darts. Each has its own linked cell and
both cells refer to the same flow address.
-/
namespace DFVS.Flat.FlowLink
open Cslib.WordRAM
open Induce (Mem)
open Slots (WritesIn Words)

/-- Registers 0 and 1 are zero and one, 2 and 3 delimit the remaining
wire records, 4 is the head base, 5 the first free cell and 6 the next
flow address. The last five registers hold the endpoints, capacity,
address of a head and its old contents. -/
def program : Program .standard 12 := [
  .branch (.eq 2 3) 39,
  .op (.load 7 2), .op (.bin .add 2 2 1),
  .op (.load 8 2), .op (.bin .add 2 2 1),
  .op (.load 9 2), .op (.bin .add 2 2 1),
  -- 7. Prepend the forward dart at the original tail.
  .op (.bin .add 10 4 7), .op (.load 11 10), .op (.store 10 5),
  .op (.store 5 8), .op (.bin .add 5 5 1),
  .op (.store 5 11), .op (.bin .add 5 5 1),
  .op (.store 5 6), .op (.bin .add 5 5 1),
  .op (.store 5 9), .op (.bin .add 5 5 1),
  .op (.store 5 1), .op (.bin .add 5 5 1),
  .op (.store 5 7), .op (.bin .add 5 5 1),
  -- 22. Prepend the backward dart, reloading the head even on a loop.
  .op (.bin .add 10 4 8), .op (.load 11 10), .op (.store 10 5),
  .op (.store 5 7), .op (.bin .add 5 5 1),
  .op (.store 5 11), .op (.bin .add 5 5 1),
  .op (.store 5 6), .op (.bin .add 5 5 1),
  .op (.store 5 9), .op (.bin .add 5 5 1),
  .op (.store 5 0), .op (.bin .add 5 5 1),
  .op (.store 5 8), .op (.bin .add 5 5 1),
  .op (.bin .add 6 6 1), .jump 0, .halt 5]

theorem fixed : program.length = 40 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  b : ℕ
  p : ℕ
  f : ℕ
  u : ℕ
  v : ℕ
  k : ℕ
  h : ℕ
  x : ℕ

def Bank.data (r : Bank) : Data 12 :=
  ⟨![0,1,r.i,r.e,r.b,r.p,r.f,r.u,r.v,r.k,r.h,r.x],r.mem⟩

private def Bank.put (r : Bank) (a : Fin 12) (n : ℕ) :=
  match a.val with
  | 2 => {r with i := n}
  | 5 => {r with p := n}
  | 6 => {r with f := n}
  | 7 => {r with u := n}
  | 8 => {r with v := n}
  | 9 => {r with k := n}
  | 10 => {r with h := n}
  | 11 => {r with x := n}
  | _ => r

private theorem Bank.set (r : Bank) (a : Fin 12) (n : ℕ) (ha : a.val = 2 ∨ a.val ≥ 5) :
    r.data.set a n = (r.put a n).data := by
  apply Data.ext
  · funext z
    fin_cases a <;> first | (exfalso; exact (by decide : ¬ _) ha) | (fin_cases z <;> rfl)
  · fin_cases a <;> rfl

abbrev Run (w pc : ℕ) (r : Bank) (pc' : ℕ) (s : Bank) (t : ℕ) :=
  Runs w program ⟨pc,r.data⟩ ⟨pc',s.data⟩ t

variable {w pc pc' t b i e p f u v k h x j q : ℕ} {r s : Bank} {M N : Mem}

private theorem load (a d : Fin 12) (n : ℕ) (hp : program[pc]? = some (.op (.load a d)))
    (ha : a.val = 2 ∨ a.val ≥ 5) (hv : r.mem (r.data.regs d) = n)
    (go : Run w (pc+1) (r.put a n) pc' s t) : Run w pc r pc' s (t+1) := by
  refine go.head _ _ _ _ (step_op (s := ⟨pc,r.data⟩) hp ?_)
  rw [Op.eval_load,Bank.set _ _ _ ha,← hv]
  rfl

private theorem plus (a c d : Fin 12) (n : ℕ) (hp : program[pc]? = some (.op (.bin .add a c d)))
    (ha : a.val = 2 ∨ a.val ≥ 5) (hn : r.data.regs c + r.data.regs d = n)
    (hw : Fits w n) (go : Run w (pc+1) (r.put a n) pc' s t) : Run w pc r pc' s (t+1) := by
  refine go.head _ _ _ _ (step_op (s := ⟨pc,r.data⟩) hp ?_)
  change r.data.put w a (r.data.regs c + r.data.regs d) = _
  rw [hn,Data.put_of_fits hw,Bank.set _ _ _ ha]

private theorem save (a d : Fin 12) (j n : ℕ) (hp : program[pc]? = some (.op (.store a d)))
    (hj : r.data.regs a = j) (hn : r.data.regs d = n)
    (go : Run w (pc+1) {r with mem := Function.update r.mem j n} pc' s t) : Run w pc r pc' s (t+1) := by
  subst j n
  exact go.head _ _ _ _ (step_op (s := ⟨pc,r.data⟩) hp rfl)

/-- One dart. The cell starts at p and its old-head field is read
from the memory immediately preceding this insertion. -/
def push (M : Mem) (b p f u v k d : ℕ) : Mem :=
  let N := Function.update M (b+u) p
  let N := Function.update N p v
  let N := Function.update N (p+1) (M (b+u))
  let N := Function.update N (p+2) f
  let N := Function.update N (p+3) k
  let N := Function.update N (p+4) d
  Function.update N (p+5) u

private theorem fetch (hi : i+3 ≤ e) (hw : Fits w e)
    (hu : M i = u) (hv : M (i+1) = v) (hk : M (i+2) = k) (j l m h x : ℕ) :
    Run w 0 ⟨M,i,e,b,p,f,j,l,m,h,x⟩ 7 ⟨M,i+3,e,b,p,f,u,v,k,h,x⟩ 7 := by
  let R : Bank := ⟨M,i,e,b,p,f,j,l,m,h,x⟩
  have start : Next w program ⟨0,R.data⟩ ⟨1,R.data⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 39) rfl,
      if_neg (show ¬(Cond.eq 2 3).Holds R.data from show i ≠ e by omega)]
  refine Relation.RelatesInSteps.head _ _ _ _ start ?_
  refine load 7 2 u rfl (by decide) hu ?_
  refine plus 2 2 1 (i+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 8 2 v rfl (by decide) hv ?_
  refine plus 2 2 1 (i+2) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  refine load 9 2 k rfl (by decide) hk ?_
  exact plus 2 2 1 (i+3) rfl (by decide) rfl (hw.of_le hi) (.refl _)

private theorem forward (ha : Fits w (b+u)) (hp : Fits w (p+6)) :
    Run w 7 ⟨M,i,e,b,p,f,u,v,k,h,x⟩ 22
      ⟨push M b p f u v k 1,i,e,b,p+6,f,u,v,k,b+u,M (b+u)⟩ 15 := by
  refine plus 10 4 7 (b+u) rfl (by decide) rfl ha ?_
  refine load 11 10 (M (b+u)) rfl (by decide) rfl ?_
  refine save 10 5 (b+u) p rfl rfl rfl ?_
  refine save 5 8 p v rfl rfl rfl ?_
  refine plus 5 5 1 (p+1) rfl (by decide) rfl (hp.of_le (by omega)) ?_
  refine save 5 11 (p+1) (M (b+u)) rfl rfl rfl ?_
  refine plus 5 5 1 (p+2) rfl (by decide) rfl (hp.of_le (by omega)) ?_
  refine save 5 6 (p+2) f rfl rfl rfl ?_
  refine plus 5 5 1 (p+3) rfl (by decide) rfl (hp.of_le (by omega)) ?_
  refine save 5 9 (p+3) k rfl rfl rfl ?_
  refine plus 5 5 1 (p+4) rfl (by decide) rfl (hp.of_le (by omega)) ?_
  refine save 5 1 (p+4) 1 rfl rfl rfl ?_
  refine plus 5 5 1 (p+5) rfl (by decide) rfl (hp.of_le (by omega)) ?_
  refine save 5 7 (p+5) u rfl rfl rfl ?_
  exact plus 5 5 1 (p+6) rfl (by decide) rfl hp (.refl _)

private theorem reverse (ha : Fits w (b+v)) (hp : Fits w (p+6)) :
    Run w 22 ⟨M,i,e,b,p,f,u,v,k,h,x⟩ 37
      ⟨push M b p f v u k 0,i,e,b,p+6,f,u,v,k,b+v,M (b+v)⟩ 15 := by
  refine plus 10 4 8 (b+v) rfl (by decide) rfl ha ?_
  refine load 11 10 (M (b+v)) rfl (by decide) rfl ?_
  refine save 10 5 (b+v) p rfl rfl rfl ?_
  refine save 5 7 p u rfl rfl rfl ?_
  refine plus 5 5 1 (p+1) rfl (by decide) rfl (hp.of_le (by omega)) ?_
  refine save 5 11 (p+1) (M (b+v)) rfl rfl rfl ?_
  refine plus 5 5 1 (p+2) rfl (by decide) rfl (hp.of_le (by omega)) ?_
  refine save 5 6 (p+2) f rfl rfl rfl ?_
  refine plus 5 5 1 (p+3) rfl (by decide) rfl (hp.of_le (by omega)) ?_
  refine save 5 9 (p+3) k rfl rfl rfl ?_
  refine plus 5 5 1 (p+4) rfl (by decide) rfl (hp.of_le (by omega)) ?_
  refine save 5 0 (p+4) 0 rfl rfl rfl ?_
  refine plus 5 5 1 (p+5) rfl (by decide) rfl (hp.of_le (by omega)) ?_
  refine save 5 8 (p+5) v rfl rfl rfl ?_
  exact plus 5 5 1 (p+6) rfl (by decide) rfl hp (.refl _)

def insert (M : Mem) (b p f u v k : ℕ) : Mem :=
  push (push M b p f u v k 1) b (p+6) f v u k 0

theorem wire (hi : i+3 ≤ e) (he : Fits w e)
    (hu : M i = u) (hv : M (i+1) = v) (hk : M (i+2) = k)
    (au : Fits w (b+u)) (av : Fits w (b+v)) (hp : Fits w (p+12))
    (hf : Fits w (f+1)) (j l m h x : ℕ) :
    Run w 0 ⟨M,i,e,b,p,f,j,l,m,h,x⟩ 0
      ⟨insert M b p f u v k,i+3,e,b,p+12,f+1,u,v,k,b+v,push M b p f u v k 1 (b+v)⟩ 39 := by
  have h₁ := fetch (b := b) (p := p) (f := f) hi he hu hv hk j l m h x
  have h₂ := forward (M := M) (i := i+3) (e := e) (h := h) (x := x)
    (f := f) (v := v) (k := k) au (hp.of_le (show p+6 ≤ p+12 by omega))
  have h₃ := reverse (M := push M b p f u v k 1) (i := i+3) (e := e) (h := b+u) (x := M (b+u))
    (f := f) (u := u) (k := k) (p := p+6) av hp
  refine (h₁.trans (h₂.trans h₃)).trans (m := 2) ?_
  refine plus 6 6 1 (f+1) rfl (by decide) rfl hf ?_
  exact .single (step_jump (t := 0) rfl)

theorem away {d z : ℕ} (ha : z ≠ b+u) (hb : z < p ∨ p+6 ≤ z) :
    push M b p f u v k d z = M z := by
  unfold push

  repeat rw [Function.update_of_ne (by omega)]

theorem frame {d : ℕ} (ha : b+u < p) : WritesIn M (push M b p f u v k d) b (p+6) :=
  fun _ h => away (by omega) (by omega)

theorem fields {d : ℕ} (M : Mem) (v f k : ℕ) (ha : b+u < p) :
    let T := push M b p f u v k d
    T (b+u) = p ∧ T p = v ∧ T (p+1) = M (b+u) ∧ T (p+2) = f ∧
      T (p+3) = k ∧ T (p+4) = d ∧ T (p+5) = u := by
  dsimp only [push]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals repeat rw [Function.update_of_ne (by omega)]
  all_goals exact Function.update_self ..

end DFVS.Flat.FlowLink
