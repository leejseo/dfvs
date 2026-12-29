import Slots
import DFVS.RamMedianBounds

/-!
# Median event times from residual arrays

Each iteration reads a live key from the graph, loads two mark words
and a rank word at that key, and writes the entry time to a fourth bank.
Both marks are interpreted by zero tests, so they may be pointers.
-/
namespace DFVS.Flat.MedianRead
open Cslib.WordRAM Cut.Net
open Slots (Words WritesIn GraphAt)
open Induce (Mem)
open Indexed (Mask)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {M N : Mem}
  {w q n sb tb rb i e g c j x y z k : ℕ}

/-- Registers 6, 7 and 8 hold the three input bases. Register 9 holds
the current key and then the output address. Registers 10, 11 and 12
receive the two mark words and the rank plus one. -/
def program : Program .standard 13 := [
  .branch (.eq 2 3) 21, .op (.load 9 2),
  .op (.bin .add 10 6 9), .op (.load 10 10),
  .op (.bin .add 11 7 9), .op (.load 11 11),
  .op (.bin .add 12 8 9), .op (.load 12 12),
  .op (.bin .add 9 9 4),
  .branch (.eq 11 0) 12, .op (.copy 11 5), .jump 14, .op (.copy 11 12), .jump 14,
  .branch (.eq 10 0) 17, .op (.store 9 0), .jump 19, .op (.store 9 11), .jump 19,
  .op (.bin .add 2 2 1), .jump 0, .halt 0]

theorem fixed : program.length = 22 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Bank where
  mem : Mem
  i : ℕ
  e : ℕ
  g : ℕ
  c : ℕ
  sb : ℕ
  tb : ℕ
  rb : ℕ
  j : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

def Bank.data (b : Bank) : Data 13 :=
  ⟨![0,2,b.i,b.e,b.g,b.c,b.sb,b.tb,b.rb,b.j,b.x,b.y,b.z],b.mem⟩

def entry (M : Mem) (q n sb tb rb : ℕ) (d : Indexed.Data V) : Bank :=
  ⟨M,8*q,8*q+2*d.vs.length,2*q,n+1,sb,tb,rb,0,0,0,0⟩

abbrev Run (w pc : ℕ) (s : Bank) (pc' : ℕ) (s' : Bank) (l : ℕ) :=
  Runs w program ⟨pc,s.data⟩ ⟨pc',s'.data⟩ l

private def Bank.put (b : Bank) (r : Fin 13) (v : ℕ) : Bank :=
  match r.val with
  | 2 => {b with i := v}
  | 9 => {b with j := v}
  | 10 => {b with x := v}
  | 11 => {b with y := v}
  | 12 => {b with z := v}
  | _ => b

private theorem Bank.set (b : Bank) (r : Fin 13) (v : ℕ) (h : r.val = 2 ∨ 9 ≤ r.val) :
    b.data.set r v = (b.put r v).data := by
  apply Data.ext
  · funext u
    fin_cases r <;> first | (exfalso; exact (by decide : ¬ _) h) | (fin_cases u <;> rfl)
  · fin_cases r <;> rfl

variable {b b' : Bank} {pc pc' l : ℕ}

private theorem add (r a b₀ : Fin 13) (v : ℕ)
    (op : program[pc]? = some (.op (.bin .add r a b₀))) (hr : r.val = 2 ∨ 9 ≤ r.val)
    (hv : b.data.regs a + b.data.regs b₀ = v) (hw : Fits w v)
    (rest : Run w (pc+1) (b.put r v) pc' b' l) : Run w pc b pc' b' (l+1) := by
  refine rest.head _ _ _ _ (step_op (s := ⟨pc,b.data⟩) op ?_)
  change Data.put w b.data r (b.data.regs a + b.data.regs b₀) = _
  rw [hv,Data.put_of_fits hw,Bank.set _ _ _ hr]

private theorem load (r a : Fin 13) (v : ℕ)
    (op : program[pc]? = some (.op (.load r a))) (hr : 9 ≤ r.val)
    (hv : b.mem (b.data.regs a) = v) (rest : Run w (pc+1) (b.put r v) pc' b' l) :
    Run w pc b pc' b' (l+1) := by
  refine rest.head _ _ _ _ (step_op (s := ⟨pc,b.data⟩) op ?_)
  change some (b.data.set r (b.mem (b.data.regs a))) = _
  rw [hv,Bank.set _ _ _ (.inr hr)]

private theorem fetch (hi : i+2 ≤ e) (hk : M i = k) (hs : Fits w (sb+k))
    (ht : Fits w (tb+k)) (hr : Fits w (rb+k)) (ho : Fits w (k+g)) :
    Run w 0 ⟨M,i,e,g,c,sb,tb,rb,j,x,y,z⟩ 9
      ⟨M,i,e,g,c,sb,tb,rb,k+g,M (sb+k),M (tb+k),M (rb+k)⟩ 9 := by
  let u := Bank.mk M i e g c sb tb rb j x y z
  refine .head _ ⟨1,u.data⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (s := ⟨0,u.data⟩) (c := .eq 2 3) (t := 21) rfl,
      if_neg (show ¬(Cond.eq 2 3).Holds u.data from show i ≠ e by omega)]
  refine load 9 2 k rfl (by decide) hk ?_
  refine add 10 6 9 (sb+k) rfl (by decide) rfl hs ?_
  refine load 10 10 (M (sb+k)) rfl (by decide) rfl ?_
  refine add 11 7 9 (tb+k) rfl (by decide) rfl ht ?_
  refine load 11 11 (M (tb+k)) rfl (by decide) rfl ?_
  refine add 12 8 9 (rb+k) rfl (by decide) rfl hr ?_
  refine load 12 12 (M (rb+k)) rfl (by decide) rfl ?_
  exact add 9 9 4 (k+g) rfl (by decide) rfl ho (.refl _)

private theorem pick (b : Bank) :
    Run w 9 b 14 {b with y := if b.y = 0 then b.z else b.c} 3 := by
  by_cases h : b.y = 0
  · rw [if_pos h]
    let a := {b with y := b.z}
    refine .head _ ⟨12,b.data⟩ _ _ ?_ ?_
    swap
    · refine .head _ ⟨13,a.data⟩ _ _ ?_ ?_
      · refine step_op (s := ⟨12,b.data⟩) (o := .copy 11 12) rfl ?_
        rw [Op.eval_copy,Bank.set _ 11 _ (by decide)]
        rfl
      exact .single (step_jump (t := 14) rfl)
    · unfold Next
      rw [step_branch (c := .eq 11 0) (t := 12) rfl,
        if_pos (show (Cond.eq 11 0).Holds b.data from h)]
  · rw [if_neg h]
    let a := {b with y := b.c}
    refine .head _ ⟨10,b.data⟩ _ _ ?_ ?_
    swap
    · refine .head _ ⟨11,a.data⟩ _ _ ?_ ?_
      · refine step_op (s := ⟨10,b.data⟩) (o := .copy 11 5) rfl ?_
        rw [Op.eval_copy,Bank.set _ 11 _ (by decide)]
        rfl
      exact .single (step_jump (t := 14) rfl)
    · unfold Next
      rw [step_branch (c := .eq 11 0) (t := 12) rfl,
        if_neg (show ¬(Cond.eq 11 0).Holds b.data from h)]

private theorem store (b : Bank) :
    Run w 14 b 19 {b with mem := Function.update b.mem b.j (if b.x = 0 then b.y else 0)} 3 := by
  by_cases h : b.x = 0
  · rw [if_pos h]
    let a := {b with mem := Function.update b.mem b.j b.y}
    refine .head _ ⟨17,b.data⟩ _ _ ?_ ?_
    swap
    · refine .head _ ⟨18,a.data⟩ _ _ ?_ ?_
      · exact step_op (s := ⟨17,b.data⟩) (o := .store 9 11) rfl rfl
      exact .single (step_jump (t := 19) rfl)
    unfold Next
    rw [step_branch (c := .eq 10 0) (t := 17) rfl,
      if_pos (show (Cond.eq 10 0).Holds b.data from h)]
  · rw [if_neg h]
    let a := {b with mem := Function.update b.mem b.j 0}
    refine .head _ ⟨15,b.data⟩ _ _ ?_ ?_
    swap
    · refine .head _ ⟨16,a.data⟩ _ _ ?_ ?_
      · exact step_op (s := ⟨15,b.data⟩) (o := .store 9 0) rfl rfl
      exact .single (step_jump (t := 19) rfl)
    unfold Next
    rw [step_branch (c := .eq 10 0) (t := 17) rfl,
      if_neg (show ¬(Cond.eq 10 0).Holds b.data from h)]

private theorem advance (b : Bank) (hi : Fits w (b.i+2)) :
    Run w 19 b 0 {b with i := b.i+2} 2 := by
  refine add 2 2 1 (b.i+2) rfl (by decide) rfl hi ?_
  exact .single (step_jump (t := 0) rfl)

def event (M : Mem) (sb tb rb n k : ℕ) :=
  if M (sb+k) = 0 then (if M (tb+k) = 0 then M (rb+k) else n+1) else 0

private theorem iteration (hi : i+2 ≤ e) (hk : M i = k) (hs : Fits w (sb+k))
    (ht : Fits w (tb+k)) (hr : Fits w (rb+k)) (ho : Fits w (k+g)) (he : Fits w e)
    (n j x y z : ℕ) :
    ∃ x' y' z', Run w 0 ⟨M,i,e,g,n+1,sb,tb,rb,j,x,y,z⟩ 0
      ⟨Function.update M (k+g) (event M sb tb rb n k),i+2,e,g,n+1,sb,tb,rb,k+g,x',y',z'⟩ 17 := by
  let u := M (sb+k)
  let v := M (tb+k)
  let r := M (rb+k)
  let b := Bank.mk M i e g (n+1) sb tb rb (k+g) u v r
  let a := {b with y := if v = 0 then r else n+1}
  let f := {a with mem := Function.update M (k+g) (event M sb tb rb n k)}
  refine ⟨u,a.y,r,?_⟩
  have go := fetch (j := j) (c := n+1) (x := x) (y := y) (z := z) hi hk hs ht hr ho
  exact ((go.trans (pick b)).trans (store a)).trans (advance f (he.of_le hi))

private theorem scan (hn : Keys.Names key q) (hi : 8*q ≤ i)
    (hS : 14*q ≤ sb) (hT : 14*q ≤ tb) (hR : 14*q ≤ rb)
    (wS : Fits w (sb+q)) (wT : Fits w (tb+q)) (wR : Fits w (rb+q))
    (he : Fits w e) (n : ℕ) (L : List V) (nd : L.Nodup) (h : i+2*L.length = e)
    (hg : Block.HoldsList i (Induce.words key (Induce.diag L)) M) (j x y z : ℕ) :
    ∃ N b, Run w 0 ⟨M,i,e,2*q,n+1,sb,tb,rb,j,x,y,z⟩ 21 b (17*L.length+1) ∧
      b.mem = N ∧ (∀ v ∈ L, N (key v+2*q) = event M sb tb rb n (key v)) ∧
      ∀ u, (∀ v ∈ L, u ≠ key v+2*q) → N u = M u := by
  induction L generalizing i M j x y z with
  | nil =>
    have : i = e := by simpa using h
    subst i
    refine ⟨M,⟨M,e,e,2*q,n+1,sb,tb,rb,j,x,y,z⟩,.single ?_,rfl,by simp,fun _ _ => rfl⟩
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 21) rfl,if_pos (by rfl)]
  | cons v L ih =>
    obtain ⟨hk,_,tail⟩ := (Block.holdsList_cons_iff.mp hg).imp_right Block.holdsList_cons_iff.mp
    rw [List.length_cons,Nat.mul_succ] at h
    obtain ⟨nv,nd⟩ := List.nodup_cons.mp nd
    have ku := hn.lt v
    let T := Function.update M (key v+2*q) (event M sb tb rb n (key v))
    obtain ⟨x',y',z',go⟩ := iteration (sb := sb) (tb := tb) (rb := rb)
      (e := e) (g := 2*q) (by omega) hk
      (wS.of_le (by omega)) (wT.of_le (by omega)) (wR.of_le (by omega))
      (he.of_le (by omega)) he n j x y z
    have rem : Block.HoldsList (i+2) (Induce.words key (Induce.diag L)) T :=
      tail.frame (fun u l _ => Function.update_of_ne (by omega) _ _)
    obtain ⟨N,b,rest,mem,out,fr⟩ := ih (i := i+2) (by omega) nd (by omega)
      rem (key v+2*q) x' y' z'
    refine ⟨N,b,?_,mem,?_,?_⟩
    · rw [List.length_cons,show 17*(L.length+1)+1 = 17+(17*L.length+1) by omega]
      exact go.trans rest
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · rw [fr (key u+2*q) (fun a h eq => nv (hn.inj (Nat.add_right_cancel eq) ▸ h))]
        exact Function.update_self _ _ _
      rw [out u hu]
      unfold event T
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    · intro u neq
      rw [fr _ (fun a h => neq a (List.mem_cons_of_mem _ h))]
      exact Function.update_of_ne (neq v (by simp)) _ _

def cost (d : Indexed.Data V) := 17*d.vs.length+2

theorem cost_le (d : Indexed.Data V) : cost d ≤ 20*d.vs.length+2 := by
  unfold cost
  omega

structure Stored (w q n sb tb rb : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (r : Node V → ℕ) (s t : Mask (Node V)) : Prop where
  words : Words w N
  frame : WritesIn M N (2*q) (3*q)
  read : ∀ v, N (key v+2*q) = RamMedian.entry n r s t v
  bound : ∀ v, RamMedian.entry n r s t v ≤ n+1
  initial : (entry M q n sb tb rb d).data.Bounded w
  trace : ∃ y, Run w 0 (entry M q n sb tb rb d) 21 y (17*d.vs.length+1) ∧ y.mem = N
  halt : run w program (cost d) ⟨0,(entry M q n sb tb rb d).data⟩ = some (0,cost d)

theorem Stored.bounded {r : Node V → ℕ} {s t : Mask (Node V)}
    (h : Stored w q n sb tb rb M N key d r s t) {f : State 13}
    (go : Runs w program ⟨0,(entry M q n sb tb rb d).data⟩ f l) : f.data.Bounded w :=
  go.bounded h.initial

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words w M) (hg : GraphAt M key d (8*q))
    (hS : 14*q ≤ sb) (hT : 14*q ≤ tb) (hR : 14*q ≤ rb)
    (wS : Fits w (sb+q)) (wT : Fits w (tb+q)) (wR : Fits w (rb+q))
    (r : Node V → ℕ) (s t : Mask (Node V)) (hr : ∀ v, r (orig v) < n)
    (hs : ∀ v, 0 < M (sb+key v) ↔ s (orig v) = true)
    (ht : ∀ v, 0 < M (tb+key v) ↔ t (orig v) = true)
    (hrb : ∀ v, M (rb+key v) = r (orig v)+1) (hw : Fits w (n+1)) :
    ∃ N, Stored w q n sb tb rb M N key d r s t := by
  unfold Indexed.Data.vol at hv
  have he : Fits w (8*q+2*d.vs.length) := wS.of_le (by omega)
  have fresh : (entry M q n sb tb rb d).data.Bounded w := by
    have h2 : Fits w 2 := he.of_le (by omega)
    have hi : Fits w (8*q) := he.of_le (by omega)
    have hg' : Fits w (2*q) := he.of_le (by omega)
    have hs' : Fits w sb := wS.of_le (by omega)
    have ht' : Fits w tb := wT.of_le (by omega)
    have hr' : Fits w rb := wR.of_le (by omega)
    refine ⟨?_,hm⟩
    intro j
    fin_cases j <;> first | exact fits_zero _ | exact h2 | exact hi | exact he | exact hg' | exact hw | exact hs' | exact ht' | exact hr'
  obtain ⟨N,b,go,mem,out,fr⟩ := scan hn (i := 8*q) le_rfl hS hT hR wS wT wR he n d.vs
    hd.verts.nodup rfl hg.diagonal 0 0 0 0
  have stop : step w program ⟨21,b.data⟩ = .halt 0 :=
    step_halt (s := ⟨21,b.data⟩) (i := 0) rfl
  refine ⟨N,?_,?_,?_,?_,fresh,⟨b,go,mem⟩,(Executes.of_runs go (Executes.halt stop)).run_eq⟩
  · rw [← mem]
    exact (go.bounded fresh).2
  · intro u h
    exact fr u (fun v _ => by have := hn.lt v; omega)
  · intro v
    rw [out v (hd.verts.all v)]
    simp only [event,RamMedian.entry,← hs v,← ht v,hrb]
    split_ifs <;> omega
  · intro v
    have := hr v
    unfold RamMedian.entry
    split_ifs <;> omega

end DFVS.Flat.MedianRead
