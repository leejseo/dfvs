import SccStore

/-!
# Clearing the live labels before a depth-first search

Use the original diagonal vertex records for both passes. Only the label
word at each live key is changed. In particular, neither the low banks
nor the order produced by the first traversal are touched.
-/
namespace DFVS.Flat.SccReset
open Cslib.WordRAM
open Induce (Mem)
open Slots (GraphAt Words WritesIn)
open SccStore (vector)

/-- Registers 0 and 1 hold zero and two. Registers 2 and 3 delimit the
unread records, 4 holds the label base, and 5 is a temporary word. -/
def program : Program .standard 6 := [
  .branch (.eq 2 3) 6, .op (.load 5 2), .op (.bin .add 5 4 5),
  .op (.store 5 0), .op (.bin .add 2 2 1), .jump 0, .halt 0]

theorem fixed : program.length = 7 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ}
  {w q b i e h x u t : ℕ} {M N : Mem}

def regs (M : Mem) (i e h x : ℕ) : Data 6 := ⟨![0,2,i,e,h,x],M⟩

def entry (M : Mem) (q b : ℕ) (d : Indexed.Data V) : State 6 :=
  ⟨0,regs M (8*q) (8*q+2*d.vs.length) (b+6*q) 0⟩

def cost (d : Indexed.Data V) := 6*d.vs.length+2

theorem cost_le (d : Indexed.Data V) : cost d ≤ 10*d.vol := by
  unfold cost Indexed.Data.vol
  omega

private theorem scratch (M : Mem) (i e h x y : ℕ) :
    (regs M i e h x).set 5 y = regs M i e h y := by
  apply Data.ext
  · funext r; fin_cases r <;> rfl
  rfl

private theorem advance (M : Mem) (i e h x : ℕ) :
    (regs M i e h x).set 2 (i+2) = regs M (i+2) e h x := by
  apply Data.ext
  · funext r; fin_cases r <;> rfl
  rfl

private theorem iteration (hi : i+2 ≤ e) (we : Fits w e)
    (hu : M i = u) (wa : Fits w (h+u)) :
    Runs w program ⟨0,regs M i e h x⟩
      ⟨0,regs (Function.update M (h+u) 0) (i+2) e h (h+u)⟩ 6 := by
  let P := Function.update M (h+u) 0
  refine Relation.RelatesInSteps.head _ ⟨1,regs M i e h x⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 2 3) (t := 6) rfl,if_neg (by change i ≠ e; omega)]
  refine Relation.RelatesInSteps.head _ ⟨2,regs M i e h u⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨1,regs M i e h x⟩) (o := .load 5 2) rfl ?_
    change some ((regs M i e h x).set 5 (M i)) = _
    rw [hu,scratch]
  refine Relation.RelatesInSteps.head _ ⟨3,regs M i e h (h+u)⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨2,regs M i e h u⟩) (o := .bin .add 5 4 5) rfl ?_
    change (regs M i e h u).put w 5 (h+u) = _
    rw [Data.put_of_fits wa,scratch]
  refine Relation.RelatesInSteps.head _ ⟨4,regs P i e h (h+u)⟩ _ _ ?_ ?_
  · exact step_op (s := ⟨3,regs M i e h (h+u)⟩) (o := .store 5 0) rfl rfl
  refine Relation.RelatesInSteps.head _ ⟨5,regs P (i+2) e h (h+u)⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨4,regs P i e h (h+u)⟩) (o := .bin .add 2 2 1) rfl ?_
    change (regs P i e h (h+u)).put w 2 (i+2) = _
    rw [Data.put_of_fits (we.of_le hi),advance]
  exact .single (step_jump (s := ⟨5,regs P (i+2) e h (h+u)⟩) (t := 0) rfl)

/-- Even the cells at unused indices within the label bank are preserved. -/
private theorem scan (L : List V) (hn : Keys.Names key q) (he : i+2*L.length = e)
    (hi : e ≤ h) (hw : Fits w (h+q)) (hr : Block.HoldsList i (vector key L) M) :
    ∃ N y, Runs w program ⟨0,regs M i e h x⟩ ⟨6,regs N e e h y⟩ (6*L.length+1) ∧
      (∀ v ∈ L, N (h+key v) = 0) ∧ (∀ z, (∀ v ∈ L, z ≠ h+key v) → N z = M z) := by
  induction L generalizing i M x with
  | nil =>
    have : i = e := by simpa using he
    subst i
    refine ⟨M,x,.single ?_,by simp,fun z _ => rfl⟩
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 6) rfl,if_pos (by rfl)]
  | cons v L ih =>
    rw [List.length_cons] at he
    rw [SccStore.cons_vec] at hr
    obtain ⟨hv,_,ht⟩ :=
      (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have hk := hn.lt v
    let P := Function.update M (h+key v) 0
    have ht' := ht.frame (mem' := P) fun z _ hz => Function.update_of_ne
      (by rw [SccStore.length_vector] at hz; omega) _ _
    obtain ⟨N,y,go,hz,fr⟩ := ih (x := h+key v) (by omega) ht'
    refine ⟨N,y,?_,?_,?_⟩
    · have step := iteration (x := x) (e := e) (h := h) (by omega)
        (hw.of_le (by omega)) hv (hw.of_le (by omega))
      rw [List.length_cons,show 6*(L.length+1)+1 = 6+(6*L.length+1) by omega]
      exact step.trans go
    · intro u hu
      by_cases ht : u ∈ L
      · exact hz _ ht
      have huv := (List.mem_cons.mp hu).resolve_right ht
      rw [fr (h+key u) (fun z heq eq => ht ((hn.inj (Nat.add_left_cancel eq)).symm ▸ heq)),huv]
      exact Function.update_self ..
    intro z hz
    rw [fr z (fun u hu => hz u (.tail _ hu))]
    exact Function.update_of_ne (hz _ (.head _)) _ _

structure Cleared (w q b : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) : Prop where
  words : Words w N
  frame : WritesIn M N (b+6*q) (b+7*q)
  zero : ∀ v, N (b+6*q+key v) = 0
  trace : ∃ y, Runs w program (entry M q b d)
    ⟨6,regs N (8*q+2*d.vs.length) (8*q+2*d.vs.length) (b+6*q) y⟩ (6*d.vs.length+1)
  halt : run w program (cost d) (entry M q b d) = some (0,cost d)
  untouched : ∀ z, (∀ v, z ≠ b+6*q+key v) → N z = M z

theorem bounded {s : State 6} (hv : d.vol ≤ q) (hm : Words w M)
    (hf : Fits w (b+7*q)) (lo : 14*q ≤ b)
    (go : Runs w program (entry M q b d) s t) : s.data.Bounded w := by
  apply go.bounded
  unfold Indexed.Data.vol at hv
  refine ⟨?_,hm⟩
  intro r
  fin_cases r <;> apply hf.of_le <;> simp [entry,regs] <;> omega

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words w M) (hf : Fits w (b+7*q)) (lo : 14*q ≤ b)
    (hg : GraphAt M key d (8*q)) : ∃ N, Cleared w q b M N key d := by
  have he : 8*q+2*d.vs.length ≤ b+6*q := by unfold Indexed.Data.vol at hv; omega
  have hw : Fits w (b+6*q+q) := hf.of_le (by omega)
  obtain ⟨N,y,go,hz,fr⟩ := scan (x := 0) d.vs hn rfl he hw hg.diagonal
  have hh : step w program
      ⟨6,regs N (8*q+2*d.vs.length) (8*q+2*d.vs.length) (b+6*q) y⟩ = .halt 0 :=
    step_halt (s := ⟨6,regs N _ _ _ y⟩) (i := 0) rfl
  refine ⟨N,(bounded (d := d) hv hm hf lo go).2,?_,fun v => hz v (hd.verts.all v),
    ⟨y,go⟩,(Executes.of_runs go (Executes.halt hh)).run_eq,?_⟩
  · intro z h
    exact fr z (fun v _ => by have := hn.lt v; omega)
  exact fun z h => fr z (fun v _ => h v)

end DFVS.Flat.SccReset
