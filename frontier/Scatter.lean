import Induce

/-!
# Copying a mask at inherited vertex keys

The program reads the diagonal records of the current graph. A record
with key a causes one load at a+s and one store at a+t. No operation
depends on the number of holes in the key space. Source, destination
and vertex records are in one memory. The destination must be disjoint
from both input blocks, in either address order.
-/
namespace DFVS.Flat.Scatter
open Cslib.WordRAM
open Induce (Mem)

/-- Register 0 holds one, 1 and 2 the cursor and stop, 3 and 4 the bank
bases, 5 the current key, 6 the source address and then its bit, and 7
the destination address. -/
def program : Program .standard 8 := [
  .branch (.eq 1 2) 9, .op (.load 5 1),
  .op (.bin .add 6 5 3), .op (.load 6 6),
  .op (.bin .add 7 5 4), .op (.store 7 6),
  .op (.bin .add 1 1 0), .op (.bin .add 1 1 0), .jump 0,
  .halt 0]

theorem fixed : program.length = 10 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def bank (M : Mem) (i e s t a b c : ℕ) : Data 8 := ⟨![1,i,e,s,t,a,b,c],M⟩

variable {V : Type} {d : Indexed.Data V} {M N : Mem} {key : V → ℕ} {A : Indexed.Mask V}
  {R i e s t w a b c : ℕ}

def entry (M : Mem) (d : Indexed.Data V) (i s t : ℕ) : State 8 :=
  ⟨0,bank M i (i+2*d.vs.length) s t 0 0 0⟩

private theorem op {pc n : ℕ} {x y : Data 8} {z : State 8} {o : Op .standard 8}
    (hp : program[pc]? = some (.op o)) (he : o.eval w x = some y)
    (h : Runs w program ⟨pc+1,y⟩ z n) : Runs w program ⟨pc,x⟩ z (n+1) :=
  h.head _ _ _ _ (step_op (s := ⟨pc,x⟩) hp he)

private theorem advance {pc n : ℕ} {z : State 8}
    (hp : program[pc]? = some (.op (.bin .add 1 1 0))) (hw : Fits w (i+1))
    (h : Runs w program ⟨pc+1,bank M (i+1) e s t a b c⟩ z n) :
    Runs w program ⟨pc,bank M i e s t a b c⟩ z (n+1) := by
  refine op hp ?_ h
  change Data.put w (bank M i e s t a b c) 1 (i+1) = _
  rw [Data.put_of_fits hw]
  apply congrArg some
  refine Data.ext ?_ rfl
  funext r
  fin_cases r <;> rfl

/-- One iteration, including the test and the jump to the next test. -/
private theorem record {u v : ℕ} (hi : i+2 ≤ e) (hw : Fits w e)
    (hs : Fits w (u+s)) (ht : Fits w (u+t)) (hk : M i = u) (hv : M (u+s) = v) :
    Runs w program ⟨0,bank M i e s t a b c⟩
      ⟨0,bank (Function.update M (u+t) v) (i+2) e s t u v (u+t)⟩ 9 := by
  have hc : ¬(Cond.eq 1 2).Holds (bank M i e s t a b c) := (show i ≠ e by omega)
  have h₀ : Next w program ⟨0,bank M i e s t a b c⟩ ⟨1,bank M i e s t a b c⟩ := by
    unfold Next
    rw [step_branch (c := .eq 1 2) (t := 9) (s := ⟨0,bank M i e s t a b c⟩) rfl,
      if_neg hc]
  refine Relation.RelatesInSteps.head _ _ _ _ h₀ ?_
  refine op (o := .load 5 1) (y := bank M i e s t u b c) rfl ?_ ?_
  · rw [Op.eval_load,← hk]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r
    fin_cases r <;> rfl
  refine op (o := .bin .add 6 5 3) (y := bank M i e s t u (u+s) c) rfl ?_ ?_
  · change Data.put w (bank M i e s t u b c) 6 (u+s) = _
    rw [Data.put_of_fits hs]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r
    fin_cases r <;> rfl
  refine op (o := .load 6 6) (y := bank M i e s t u v c) rfl ?_ ?_
  · rw [Op.eval_load,← hv]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r
    fin_cases r <;> rfl
  refine op (o := .bin .add 7 5 4) (y := bank M i e s t u v (u+t)) rfl ?_ ?_
  · change Data.put w (bank M i e s t u v c) 7 (u+t) = _
    rw [Data.put_of_fits ht]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r
    fin_cases r <;> rfl
  refine op (o := .store 7 6) (y := bank (Function.update M (u+t) v) i e s t u v (u+t))
    rfl rfl ?_
  refine advance rfl (hw.of_le (by omega)) ?_
  refine advance rfl (hw.of_le hi) ?_
  exact .single (step_jump (t := 0) rfl)

/-- Induct on the list of records, preserving every cell except the
destination words belonging to the records already processed. -/
private theorem scan (vs : List V) (hvs : vs.Nodup) (hk : ∀ v, key v < R)
    (hinj : Function.Injective key) (hs : s+R ≤ t ∨ t+R ≤ s)
    (hi : e ≤ t ∨ t+R ≤ i) (he : i+2*vs.length = e)
    (hw : Fits w e) (hsrc : Fits w (s+R)) (hdst : Fits w (t+R))
    (hr : Block.HoldsList i (Induce.words key (Induce.diag vs)) M)
    (ha : ∀ v, M (key v+s) = (A v).toNat) :
    ∃ x : Data 8, Runs w program ⟨0,bank M i e s t a b c⟩ ⟨9,x⟩ (9*vs.length+1) ∧
      x.regs 0 = 1 ∧ (∀ v ∈ vs, x.mem (key v+t) = (A v).toNat) ∧
      ∀ z, (∀ v ∈ vs, z ≠ key v+t) → x.mem z = M z := by
  induction vs generalizing i M a b c with
  | nil =>
    have : i = e := by simpa using he
    subst i
    refine ⟨bank M e e s t a b c,.single ?_,rfl,by simp,fun _ _ => rfl⟩
    unfold Next
    rw [step_branch (c := .eq 1 2) (t := 9) (s := ⟨0,bank M e e s t a b c⟩) rfl,
      if_pos (show (Cond.eq 1 2).Holds (bank M e e s t a b c) from rfl)]
  | cons v vs ih =>
    obtain ⟨hv,hvs⟩ := List.nodup_cons.mp hvs
    rw [List.length_cons,Nat.mul_succ] at he
    obtain ⟨hkey,_,hr⟩ :=
      (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have hkv := hk v
    have hstep := record (a := a) (b := b) (c := c) (t := t) (by omega) hw
      (hsrc.of_le (by omega)) (hdst.of_le (by omega)) hkey (ha v)
    let P := Function.update M (key v+t) (A v).toNat
    have hrest := hr.frame (mem' := P) fun z hl hu => by
      rw [Induce.length_words,List.length_map] at hu
      exact Function.update_of_ne (by omega) _ _
    have ha' (u : V) : P (key u+s) = (A u).toNat := by
      have hku := hk u
      unfold P
      rw [Function.update_of_ne (by omega)]
      exact ha u
    obtain ⟨x,run,hreg,hout,frame⟩ := ih (i := i+2) (a := key v) (b := (A v).toNat)
      (c := key v+t) hvs (by omega) (by omega) hrest ha'
    refine ⟨x,?_,hreg,?_,?_⟩
    · rw [List.length_cons,show 9*(vs.length+1)+1 = 9+(9*vs.length+1) by omega]
      exact hstep.trans run
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · rw [frame (key u+t) (fun v' hv' he => hv (hinj (Nat.add_right_cancel he) ▸ hv'))]
        exact Function.update_self _ _ _
      · exact hout u hu
    · intro z hz
      rw [frame z (fun u hu => hz u (List.mem_cons_of_mem _ hu))]
      exact Function.update_of_ne (hz v (by simp)) _ _

/-- The result records the machine trace, the halt and the sparse frame.
The larger fuel bound allows a common budget with other mask copies. -/
structure Copied (w : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (A : Indexed.Mask V) (R i s t : ℕ) : Prop where
  written : ∀ v, N (key v+t) = (A v).toNat
  frame : ∀ z, z < t ∨ t+R ≤ z → N z = M z
  untouched : ∀ z, (∀ v, z ≠ key v+t) → N z = M z
  trace : ∃ x : Data 8, Runs w program (entry M d i s t) ⟨9,x⟩ (9*d.vs.length+1) ∧
    x.mem = N ∧ x.regs 0 = 1
  halt : run w program (16*d.vs.length+4) (entry M d i s t) = some (1,9*d.vs.length+2)

theorem copy (hd : d.Valid) (hk : ∀ v, key v < R) (hinj : Function.Injective key)
    (hs : s+R ≤ t ∨ t+R ≤ s) (hi : i+2*d.vs.length ≤ t ∨ t+R ≤ i)
    (hw : Fits w (i+2*d.vs.length)) (hsrc : Fits w (s+R)) (hdst : Fits w (t+R))
    (hr : Block.HoldsList i (Induce.vertices key d) M)
    (ha : ∀ v, M (key v+s) = (A v).toNat) :
    ∃ N, Copied w M N key d A R i s t := by
  obtain ⟨x,run,hreg,hv,frame⟩ :=
    scan (a := 0) (b := 0) (c := 0) d.vs hd.verts.nodup hk hinj hs hi rfl hw hsrc hdst hr ha
  refine ⟨x.mem,fun v => hv v (hd.verts.all v),?_,fun z hz => frame z (fun v _ => hz v),
    ⟨x,run,rfl,hreg⟩,?_⟩
  · intro z hz
    exact frame z (fun v _ => by have := hk v; omega)
  · have hx : step w program ⟨9,x⟩ = .halt (x.regs 0) :=
      step_halt (i := 0) (s := ⟨9,x⟩) rfl
    rw [hreg] at hx
    exact run_mono (Executes.of_runs run (Executes.halt hx)).run_eq (by omega)

theorem Copied.fits (h : Copied w M N key d A R i s t) (hm : ∀ z, Fits w (M z))
    (ho : Fits w 1) : ∀ z, Fits w (N z) := by
  intro z
  by_cases hz : ∃ v, z = key v+t
  · obtain ⟨v,rfl⟩ := hz
    rw [h.written]
    exact ho.of_le (by cases A v <;> decide)
  · rw [h.untouched z (fun v he => hz ⟨v,he⟩)]
    exact hm z

theorem bounded (hm : ∀ z, Fits w (M z)) (ho : Fits w 1)
    (hw : Fits w (i+2*d.vs.length)) (hsrc : Fits w (s+R)) (hdst : Fits w (t+R))
    {z : State 8} {n : ℕ} (hr : Runs w program (entry M d i s t) z n) :
    z.data.Bounded w := by
  apply hr.bounded
  refine ⟨?_,hm⟩
  intro r
  have hi : Fits w i := hw.of_le (by omega)
  have hs : Fits w s := hsrc.of_le (by omega)
  have ht : Fits w t := hdst.of_le (by omega)
  fin_cases r <;> first | exact ho | exact hi | exact hw | exact hs | exact ht | exact fits_zero w

end DFVS.Flat.Scatter
