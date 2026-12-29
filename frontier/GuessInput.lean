import Reinsert
import Slots

/-!
# Initial state for enumerating compression guesses

The enlarged mask is in the first or second working bank. The zero
bank and all graph records must remain intact. We use Reinsert.program
in list mode with the output below the records, preserving the order
that the indexed subset iterator uses.
-/
namespace DFVS.Flat.GuessInput
open Cslib.WordRAM
open Induce (Mem Marks Writes vertices words diag)
open Slots (Words GraphAt BankAt WritesIn width)
open Indexed (Mask Code oracleFree)
open Reinsert (program)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W : Mask V}
  {M N : Mem} {w i e h p q g l a b r : ℕ} {x y : Data 13}

/-! ### Listing in the gap before the records -/

private def regs (M : Mem) (i e h p a b r : ℕ) :=
  (Reinsert.Bank.mk M i e h p 0 0 0 a b r 0).data

private abbrev Run (w i : ℕ) (d : Data 13) (j : ℕ) (f : Data 13) (t : ℕ) :=
  Runs w program ⟨i,d⟩ ⟨j,f⟩ t

private theorem test (c : Cond 13) (j : ℕ) (hf : program[i]? = some (.branch c j))
    (hc : c.Holds x) (go : Run w j x e y l) : Run w i x e y (l+1) := by
  refine go.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨i,x⟩) hf,if_pos hc]

private theorem skip (c : Cond 13) (j : ℕ) (hf : program[i]? = some (.branch c j))
    (hc : ¬c.Holds x) (go : Run w (i+1) x e y l) : Run w i x e y (l+1) := by
  refine go.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨i,x⟩) hf,if_neg hc]

private theorem load (u v : Fin 13) (z : ℕ) (hf : program[i]? = some (.op (.load u v)))
    (hz : x.mem (x.regs v) = z) (go : Run w (i+1) (x.set u z) e y l) :
    Run w i x e y (l+1) := by
  subst z
  exact go.head _ _ _ _ (step_op (s := ⟨i,x⟩) hf rfl)

private theorem add (u v s : Fin 13) (z : ℕ)
    (hf : program[i]? = some (.op (.bin .add u v s)))
    (hz : x.regs v+x.regs s = z) (hw : Fits w z) (go : Run w (i+1) (x.set u z) e y l) :
    Run w i x e y (l+1) := by
  subst z
  exact go.head _ _ _ _ (step_op (s := ⟨i,x⟩) hf (Data.put_of_fits hw))

private theorem last (hr : ∀ u, x.regs u = y.regs u) (hm : x.mem = y.mem) :
    Run w i x i y 0 := by
  rw [Data.ext (funext hr) hm]
  exact .refl _

private theorem readBit (hi : i+2 ≤ e) (hw : Fits w e)
    {u : ℕ} (hu : M i = u) (hl : u+h < i) (s : Bool) (hs : M (u+h) = s.toNat) :
    Run w 0 (regs M i e h p a b r) 15 (regs M (i+2) e h p u (u+h) s.toNat) 7 := by
  refine skip (.eq 2 3) 19 rfl (show i ≠ e by omega) ?_
  refine load 9 2 u rfl hu ?_
  refine add 2 2 1 (i+1) rfl rfl (hw.of_le (by omega)) ?_
  refine add 2 2 1 (i+2) rfl rfl (hw.of_le hi) ?_
  refine add 10 9 4 (u+h) rfl rfl (hw.of_le (by omega)) ?_
  refine load 11 10 s.toNat rfl hs ?_
  refine test (.eq 12 0) 15 rfl rfl ?_
  refine last ?_ rfl
  intro z
  fin_cases z <;> rfl

private theorem appendKey (hp : Fits w (p+1)) :
    Run w 15 (regs M i e h p a b 1) 0
      (regs (Function.update M p a) i e h (p+1) a b 1) 4 := by
  refine skip (.eq 11 0) 0 rfl (by decide : (1:ℕ) ≠ 0) ?_
  refine Relation.RelatesInSteps.head _ _ _ _
    (step_op (s := ⟨16,_⟩) (p := program) (o := .store 5 9) rfl rfl) ?_
  refine add 5 5 1 (p+1) rfl rfl hp ?_
  refine Relation.RelatesInSteps.head _ _ _ _
    (step_jump (s := ⟨18,_⟩) (p := program) (t := 0) rfl) ?_
  refine last ?_ rfl
  intro z
  fin_cases z <;> rfl

private theorem single (M : Mem) (p u : ℕ) : Writes M p [u] (Function.update M p u) := by
  constructor
  · rw [Block.holdsList_cons_iff]
    exact ⟨Function.update_self ..,Block.holdsList_nil _ _⟩
  intro z hz
  change z < p ∨ p+1 ≤ z at hz
  exact Function.update_of_ne (by omega) _ _

private theorem lowScan (L : List V) (hm : Marks M key W h i)
    (hr : Block.HoldsList i (words key (diag L)) M)
    (he : i+2*L.length = e) (hp : p+L.length ≤ i) (hw : Fits w e)
    (hl : ∀ v, key v+h < p) :
    let A := (L.filter W).map key
    ∃ N a' b' r', Writes M p A N ∧
      Run w 0 (regs M i e h p a b r) 23 (regs N e e h (p+A.length) a' b' r')
        (8*L.length+3*A.length+2) := by
  induction L generalizing M i p a b r with
  | nil =>
    have : i = e := by simpa using he
    subst i
    refine ⟨M,a,b,r,⟨Block.holdsList_nil _ _,fun _ _ => rfl⟩,?_⟩
    refine test (.eq 2 3) 19 rfl rfl ?_
    exact test (.eq 12 0) 23 rfl rfl (.refl _)
  | cons u L ih =>
    rw [List.length_cons] at he hp
    obtain ⟨hu,_,ht⟩ := (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have read := readBit (a := a) (b := b) (r := r) (p := p) (by omega) hw hu
      (hm.below u) _ (hm.read u)
    dsimp only
    cases hx : W u with
    | false =>
      rw [hx,Bool.toNat_false] at read
      have step : Run w 15 (regs M (i+2) e h p (key u) (key u+h) 0) 0
          (regs M (i+2) e h p (key u) (key u+h) 0) 1 :=
        test (.eq 11 0) 0 rfl rfl (.refl _)
      have hm' : Marks M key W h (i+2) :=
        ⟨fun z => (hm.below z).trans_le (by omega),hm.read⟩
      obtain ⟨N,a',b',r',out,go⟩ := ih (p := p) (a := key u) (b := key u+h) (r := 0)
        hm' ht (by omega) (by omega) hl
      rw [List.filter_cons_of_neg (by simp [hx] : ¬ W u),List.length_cons]
      refine ⟨N,a',b',r',out,?_⟩
      rw [show 8*(L.length+1)+3*((L.filter W).map key).length+2 =
          8+(8*L.length+3*((L.filter W).map key).length+2) by omega]
      exact (read.trans step).trans go
    | true =>
      rw [hx,Bool.toNat_true] at read
      have step := read.trans (appendKey (hw.of_le (by omega)))
      have out := single M p (key u)
      have hm' : Marks (Function.update M p (key u)) key W h (i+2) :=
        ⟨fun z => (hm.below z).trans_le (by omega),
          fun z => (out.away _ (.inl (hl z))).trans (hm.read z)⟩
      have ht' := ht.frame (mem' := Function.update M p (key u)) fun z hz _ =>
        out.away z (.inr (by simp only [List.length_singleton]; omega))
      obtain ⟨N,a',b',r',tail,go⟩ := ih (p := p+1) (a := key u) (b := key u+h) (r := 1)
        hm' ht' (by omega) (by omega) (fun z => Nat.lt_succ_of_lt (hl z))
      rw [List.filter_cons_of_pos hx,List.map_cons,List.length_cons,List.length_cons]
      refine ⟨N,a',b',r',out.append tail,?_⟩
      rw [show p+(((L.filter W).map key).length+1) = p+1+((L.filter W).map key).length by omega,
        show 8*(L.length+1)+3*(((L.filter W).map key).length+1)+2 =
          11+(8*L.length+3*((L.filter W).map key).length+2) by omega]
      exact step.trans go

/-- The destination can be on either side of the vertex array. -/
theorem extract_separated (hm : Marks M key W h i) (hr : Block.HoldsList i (vertices key d) M)
    (sep : p+d.vs.length ≤ i ∨ i+2*d.vs.length ≤ p) (hl : ∀ v, key v+h < p)
    (hi : Fits w (i+2*d.vs.length)) (hp : Fits w (p+d.vs.length)) :
    ∃ N, Reinsert.Extracted w M N key d W i h p := by
  rcases sep with lo|high
  · obtain ⟨N,a,b,r,out,go⟩ := lowScan (a := 0) (b := 0) (r := 0) d.vs hm hr rfl lo hi hl
    refine ⟨N,?_,⟨hm.below,fun z => (out.away _ (.inl (hl z))).trans (hm.read z)⟩,a,b,r,?_⟩
    · rw [Reinsert.keys,Indexed.Data.val_list]; exact out
    rw [← Indexed.Data.val_list d W] at go
    rw [show (d.list W).val.length = (Reinsert.keys key d W).length by
      simp only [Reinsert.keys,List.length_map]]
    exact go
  exact Reinsert.extract hm hr high hp

/-! ### Layout at a compression call -/

variable [DecidableEq V] [Fintype V]

theorem time_le (d : Indexed.Data V) (W : Mask V) (j : ℕ) :
    Reinsert.listTime d W ≤ 20*(d.compressKnown oracleFree W j).time := by
  simp only [Reinsert.listTime,Indexed.Data.compressKnown,Indexed.Data.subsets,Code.time_bind,
    Indexed.Data.time_list,Indexed.Data.val_list]
  have := List.length_filter_le W d.vs
  omega

/-- The output list and the zero bank are ready for the subset loop.
Only live keys are constrained in the mask banks. -/
structure Ready (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) (g : ℕ)
    (M N : Mem) : Prop where
  trace : Reinsert.Extracted (width q) M N key d W (8*q) g (4*q)
  run : Cslib.WordRAM.run (width q) program (Reinsert.listTime d W)
      ⟨0,(Reinsert.listEntry M d (8*q) g (4*q)).data⟩ =
        some (4*q+(d.vs.filter W).length,Reinsert.listTime d W)
  held : Block.HoldsList (4*q) ((d.vs.filter W).map key) N
  frame : WritesIn M N (4*q) (5*q)
  words : Words (width q) N
  zero : BankAt N key Indexed.zero 0
  fits : Fits (width q) (4*q+(d.vs.filter W).length)
  nodup : (d.vs.filter W).Nodup
  input : BankAt N key W g
  cost : ∀ j, Reinsert.listTime d W ≤ 20*(d.compressKnown oracleFree W j).time
  keys_nodup : ((d.vs.filter W).map key).Nodup
  diagonal : Block.HoldsList (8*q) (vertices key d) N
  bounded : ∀ (s : State 13) (t : ℕ), Runs (width q) program
    ⟨0,(Reinsert.listEntry M d (8*q) g (4*q)).data⟩ s t → s.data.Bounded (width q)

theorem from_diagonal (hd : d.Valid) (hv : d.vol ≤ q) (hn : Keys.Names key q)
    (hm : Words (width q) M) (hg : Block.HoldsList (8*q) (vertices key d) M)
    (hz : BankAt M key Indexed.zero 0) (hw : BankAt M key W g)
    (hlow : q ≤ g) (hhigh : g+q ≤ 3*q) :
    ∃ N, Ready q key d W g M N := by
  have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos _) hv
  unfold Indexed.Data.vol at hv
  have fit : Fits (width q) (14*q) := by
    simpa [Slots.stride] using Slots.room hq (Nat.zero_le (2*q))
  have marks : Marks M key W g (8*q) :=
    ⟨fun u => by have := hn.lt u; omega,hw⟩
  obtain ⟨N,go⟩ := extract_separated (p := 4*q) marks hg (.inl (by omega))
    (fun u => by have := hn.lt u; omega) (fit.of_le (by omega)) (fit.of_le (by omega))
  have hs := List.length_filter_le W d.vs
  have out := go.written
  rw [Reinsert.keys,Indexed.Data.val_list] at out
  have frame : WritesIn M N (4*q) (5*q) := by
    intro z h
    exact out.away z (by rw [List.length_map]; omega)
  have ne := hd.verts.nodup.filter W
  have bounds : ∀ (s : State 13) (t : ℕ), Runs (width q) program
      ⟨0,(Reinsert.listEntry M d (8*q) g (4*q)).data⟩ s t → s.data.Bounded (width q) := by
    intro s t r
    apply r.bounded
    refine ⟨?_,hm⟩
    intro z
    fin_cases z <;> first | exact fits_zero _ | skip
    all_goals apply fit.of_le
    all_goals simp [Reinsert.listEntry,Reinsert.Bank.data]; omega
  refine ⟨N,go,?_,out.held,frame,?_,hz.frame hn.lt (frame.keep (.inl (by omega))),
    fit.of_le (by omega),ne,go.input.read,time_le d W,ne.map hn.inj,
    hg.frame (fun z lo _ => frame z (.inr (by omega))),bounds⟩
  · simpa only [Reinsert.keys,Indexed.Data.val_list,List.length_map] using go.halt
  obtain ⟨_,_,_,r⟩ := go.trace
  exact (bounds _ _ r).2

theorem setup (hd : d.Valid) (hv : d.vol ≤ q) (hn : Keys.Names key q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (hz : BankAt M key Indexed.zero 0) (hw : BankAt M key W g)
    (hlow : q ≤ g) (hhigh : g+q ≤ 3*q) :
    ∃ N, Ready q key d W g M N :=
  from_diagonal hd hv hn hm hg.diagonal hz hw hlow hhigh

theorem Ready.graph (h : Ready q key d W g M N) (hg : GraphAt M key d (8*q)) :
    GraphAt N key d (8*q) :=
  Block.HoldsList.frame hg fun z lo _ => h.frame z (.inr (by omega))

end DFVS.Flat.GuessInput
