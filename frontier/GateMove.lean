import GateMachine

/-! # Moves in the selector program -/
namespace DFVS.Flat.GateMachine
open Cslib.WordRAM
open Induce (Mem)
open Indexed (Mask Code zero)
open Slots (BankAt Words GraphAt width WritesIn)

variable {a : Config} {w i j k c r u v x y : ℕ} {b : Bank} {M : Mem}

theorem mismatch (h : b.c ≠ a.s) : Run w a 0 b 27 b 2 :=
  no (.eq 7 8) 2 rfl h (jump 27 rfl (.refl _))

private theorem power (hw : Fits w (4^a.p)) (h : i+j = a.p)
    (M : Mem) (r x y c k : ℕ) :
    Run w a 4 ⟨M,r,x,y,c,k,i,4^j⟩ 9 ⟨M,r,x,y,c,k,0,4^a.p⟩ (5*i+1) := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add] at h
    subst j
    exact yes (.eq 11 0) 9 rfl rfl (.refl _)
  | succ i ih =>
    have le : Fits w (4^(j+1)) := hw.of_le (Nat.pow_le_pow_right (by decide) (by omega))
    have l : Fits w (4^j+4^j) := le.of_le (by rw [pow_succ]; omega)
    have inc : Fits w i := hw.of_le (by
      have lt : a.p < 2^a.p := Nat.lt_two_pow_self
      have e := Nat.pow_le_pow_left (by decide : 2 ≤ 4) a.p
      omega)
    rw [show 5*(i+1)+1 = 5+(5*i+1) by omega]
    have step : Run w a 4 ⟨M,r,x,y,c,k,i+1,4^j⟩ 4 ⟨M,r,x,y,c,k,i,4^(j+1)⟩ 5 := by
      refine no (.eq 11 0) 9 rfl (show i+1 ≠ 0 by omega) ?_
      refine alu .add 12 12 12 (4^j+4^j) rfl (by decide) rfl l ?_
      refine alu .add 12 12 12 (4^(j+1)) rfl (by decide) ?_ le ?_
      · change 4^j+4^j+(4^j+4^j) = 4^(j+1)
        rw [pow_succ]; omega
      refine alu .sub 11 11 1 i rfl (by decide) rfl inc ?_
      exact jump 4 rfl (.refl _)
    exact step.trans (ih (by omega))

theorem beginCount (hw : Fits w (4^a.p)) (h : b.c = a.s) :
    Run w a 0 b 9 {b with u := 0,v := 4^a.p} (5*a.p+4) := by
  refine yes (.eq 7 8) 2 rfl h ?_
  refine copy 11 9 a.p rfl (by decide) rfl ?_
  refine copy 12 1 1 rfl (by decide) rfl ?_
  exact power (j := 0) hw rfl _ _ _ _ _ _

theorem nextTicket (h : b.v ≠ 0) (hw : Fits w b.v) :
    Run w a 9 b 41 {b with v := b.v-1} 3 := by
  refine no (.eq 12 0) 27 rfl h ?_
  refine alu .sub 12 12 1 (b.v-1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
  exact jump 41 rfl (.refl _)

theorem stop (h : b.v = 0) : Run w a 9 b 27 b 1 :=
  yes (.eq 12 0) 27 rfl h (.refl _)

theorem retry (h : b.u = 0) : Run w a 12 b 9 b 1 :=
  yes (.eq 11 0) 9 rfl h (.refl _)

theorem accept (h : b.u = 1) : Run w a 12 b 13 b 1 :=
  no (.eq 11 0) 9 rfl (show b.u ≠ 0 by omega) (.refl _)

theorem saved (h : b.k = 0) : Run w a 13 b 27 b 1 :=
  yes (.eq 10 0) 27 rfl h (.refl _)

theorem select (h : b.k = 1) : Run w a 13 b 17 {b with k := 0} 3 := by
  refine no (.eq 10 0) 27 rfl (show b.k ≠ 0 by omega) ?_
  refine alu .sub 10 10 1 0 rfl (by decide) (show b.k-1 = 0 by omega) (fits_zero _) ?_
  exact yes (.eq 10 0) 17 rfl rfl (.refl _)

theorem consume (h : 1 < b.k) (hf : Fits w b.k) : Run w a 13 b 27 {b with k := b.k-1} 4 := by
  refine no (.eq 10 0) 27 rfl (show b.k ≠ 0 by omega) ?_
  refine alu .sub 10 10 1 (b.k-1) rfl (by decide) rfl (hf.of_le (by omega)) ?_
  exact no (.eq 10 0) 17 rfl (show b.k-1 ≠ 0 by omega) (jump 27 rfl (.refl _))

theorem reset (b : Bank) : Run w a 27 b 28 {b with i := a.e} 1 :=
  copy 4 3 a.e rfl (by decide) rfl (.refl _)

theorem finish (h : b.i = 12*a.q) : Run w a 28 b 40 b 1 ∧
    step w program (atPC a 40 b) = .halt 1 :=
  ⟨yes (.eq 4 2) 40 rfl h (.refl _),step_halt (s := atPC a 40 b) (i := 1) rfl⟩

/-- A carry updates the bit and the running cardinality. -/
def flip (b : Bank) (i z y c : ℕ) : Bank :=
  {b with mem := Function.update b.mem z y, i := i, x := z, y := 1-y, c := c}

private theorem fetchKey (lo : 12*a.q ≤ i) (hf : Fits w i)
    (hk : b.mem i = x) (hx : x < a.q) (hi : b.i = i+1) (hv : b.mem (x+6*a.q) = y) :
    Run w a 28 b 33 {b with i := i, x := x+6*a.q, y := y} 5 := by
  refine no (.eq 4 2) 40 rfl (show b.i ≠ 12*a.q by omega) ?_
  refine alu .sub 4 4 1 i rfl (by decide) (show b.i-1 = i by omega) hf ?_
  refine load 5 4 x rfl (by decide) hk ?_
  refine alu .add 5 5 13 (x+6*a.q) rfl (by decide) rfl (hf.of_le (by omega)) ?_
  exact load 6 5 y rfl (by decide) hv (.refl _)

theorem raise (lo : 12*a.q ≤ i) (hf : Fits w i)
    (hk : b.mem i = x) (hx : x < a.q) (hi : b.i = i+1) (hv : b.mem (x+6*a.q) = 0)
    (fc : Fits w (b.c+1)) :
    Run w a 28 b 0 (flip b i (x+6*a.q) 1 (b.c+1)) 9 := by
  have step := fetchKey lo hf hk hx hi hv
  refine step.trans (m := 4) ?_
  refine yes (.eq 6 0) 37 rfl rfl ?_
  refine save 5 1 1 (x+6*a.q) rfl rfl rfl ?_
  refine alu .add 7 7 1 (b.c+1) rfl (by decide) rfl fc ?_
  exact jump 0 rfl (.refl _)

theorem lower (lo : 12*a.q ≤ i) (hf : Fits w i)
    (hk : b.mem i = x) (hx : x < a.q) (hi : b.i = i+1) (hv : b.mem (x+6*a.q) = 1)
    (fc : Fits w (b.c-1)) :
    Run w a 28 b 28 (flip b i (x+6*a.q) 0 (b.c-1)) 9 := by
  have step := fetchKey lo hf hk hx hi hv
  refine step.trans (m := 4) ?_
  refine no (.eq 6 0) 37 rfl (by exact (by decide : (1:ℕ) ≠ 0)) ?_
  refine save 5 0 0 (x+6*a.q) rfl rfl rfl ?_
  refine alu .sub 7 7 1 (b.c-1) rfl (by decide) rfl fc ?_
  exact jump 28 rfl (.refl _)

private theorem saveOne (f : Fits w (14*a.q))
    (hi : b.i+2 ≤ 8*a.q+2*a.n) (hn : a.n ≤ a.q)
    (hk : b.mem b.i = x) (hx : x < a.q) (hv : b.mem (x+6*a.q) = y) :
    Run w a 18 b 18
      {b with mem := Function.update b.mem (x+7*a.q) y, i := b.i+2, x := x+7*a.q, y := y} 9 := by
  refine no (.eq 4 16) 27 rfl (show b.i ≠ 8*a.q+2*a.n by omega) ?_
  refine load 5 4 x rfl (by decide) hk ?_
  refine alu .add 6 5 13 (x+6*a.q) rfl (by decide) rfl (f.of_le (by omega)) ?_
  refine load 6 6 y rfl (by decide) hv ?_
  refine alu .add 5 5 14 (x+7*a.q) rfl (by decide) rfl (f.of_le (by omega)) ?_
  refine save 5 6 y (x+7*a.q) rfl rfl rfl ?_
  refine alu .add 4 4 1 (b.i+1) rfl (by decide) rfl (f.of_le (by omega)) ?_
  refine alu .add 4 4 1 (b.i+2) rfl (by decide) rfl (f.of_le (by omega)) ?_
  exact jump 18 rfl (.refl _)

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {X : Mask V}

private theorem saveScan (h : Ready a w key d) (b : Bank) (L : List V)
    (nd : L.Nodup) (lo : 8*a.q ≤ b.i) (hi : b.i+2*L.length = 8*a.q+2*a.n)
    (g : Block.HoldsList b.i (Induce.words key (Induce.diag L)) b.mem)
    (hb : BankAt b.mem key X (6*a.q)) :
    ∃ z, Run w a 18 b 27 z (9*L.length+1) ∧ z.c = b.c ∧ z.k = b.k ∧
      (∀ v ∈ L, z.mem (key v+7*a.q) = (X v).toNat) ∧
      ∀ u, (∀ v ∈ L, u ≠ key v+7*a.q) → z.mem u = b.mem u := by
  induction L generalizing b with
  | nil =>
    have eq : b.i = 8*a.q+2*a.n := by simpa using hi
    exact ⟨b,yes (.eq 4 16) 27 rfl eq (.refl _),rfl,rfl,by simp,fun _ _ => rfl⟩
  | cons v L ih =>
    obtain ⟨nv,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨k,_,tail⟩ := (Block.holdsList_cons_iff.mp g).imp_right Block.holdsList_cons_iff.mp
    rw [List.length_cons,Nat.mul_succ] at hi
    have hv := h.hn.lt v
    have hn := h.hv
    unfold Indexed.Data.vol at hn
    have step := saveOne h.fits (by omega) (by rw [h.count]; omega) k hv (hb v)
    let r := {b with mem := Function.update b.mem (key v+7*a.q) (X v).toNat, i := b.i+2, x := key v+7*a.q, y := (X v).toNat}
    have fr : WritesIn b.mem r.mem (7*a.q) (8*a.q) :=
      fun _ hh => Function.update_of_ne (by omega) _ _
    have tg : Block.HoldsList r.i (Induce.words key (Induce.diag L)) r.mem :=
      tail.frame fun _ l _ => fr _ (.inr (by omega))
    obtain ⟨z,rest,card,rank,out,away⟩ := ih r nd (by dsimp [r]; omega) (by dsimp [r]; omega)
      tg (hb.frame h.hn.lt (fr.keep (.inl (by omega))))
    refine ⟨z,?_,card,rank,?_,?_⟩
    · rw [List.length_cons,show 9*(L.length+1)+1 = 9+(9*L.length+1) by omega]
      exact step.trans rest
    · intro u l
      rcases List.mem_cons.mp l with rfl|inside
      · rw [away (key u+7*a.q) (fun v he e => nv ((h.hn.inj (Nat.add_right_cancel e)).symm ▸ he))]
        exact Function.update_self ..
      exact out u inside
    · intro i ne
      rw [away i (fun u he => ne u (.tail _ he))]
      exact Function.update_of_ne (ne v (.head _)) _ _

theorem capture (h : Ready a w key d) (g : GraphAt b.mem key d (8*a.q))
    (hb : BankAt b.mem key X (6*a.q)) (hm : Words (width a.q) b.mem) :
    ∃ z, Run w a 17 b 27 z (9*d.vs.length+2) ∧ z.c = b.c ∧ z.k = b.k ∧
      BankAt z.mem key X (7*a.q) ∧ Words (width a.q) z.mem ∧ WritesIn b.mem z.mem (7*a.q) (8*a.q) := by
  obtain ⟨z,go,c,k,out,away⟩ := saveScan h {b with i := 8*a.q} d.vs h.hd.verts.nodup
    le_rfl (by rw [h.count]) g.diagonal hb
  refine ⟨z,copy 4 15 (8*a.q) rfl (by decide) rfl go,c,k,fun v => out v (h.hd.verts.all v),?_,
    fun _ he => away _ (fun v _ => by have := h.hn.lt v; omega)⟩

  intro i
  by_cases he : ∃ v, i = key v+7*a.q
  · obtain ⟨v,rfl⟩ := he
    rw [out v (h.hd.verts.all v),← hb v]
    exact hm _
  rw [away i (fun v _ e => he ⟨v,e⟩)]
  exact hm _

end DFVS.Flat.GateMachine
