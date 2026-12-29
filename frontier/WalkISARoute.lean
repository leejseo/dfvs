import WalkISACut
import WalkISAColor

/-! # Ordered graph commands of a recursive ticket -/
namespace DFVS.Flat.WalkISA
open WalkCalls (Request Node total ticket debit Flow)
open WalkState (Held Updated updateCost)
open Slots (BankAt GraphAt Keep Words width stride)
open Induce (Mem)
open Indexed (Mask State)
open Shade (slot)
open MaskLoad (Setup)
open WalkRun (Trace Finished)

variable {V : Type} [DecidableEq V] [Fintype V] {h b q : ℕ} {d : Indexed.Data V}
  {key : V → ℕ} {M N : Mem}

inductive Route (d : Indexed.Data V) (W : Mask V) :
    Bool → ℕ → (ℕ → Mask V) → State V → List (Request V h b) → State V → List Job → Prop where
  | still {r : Bool} (i : ℕ) (P : ℕ → Mask V) (x : State V) : Route d W r i P x [] x []
  | leaf {r : Bool} (P : ℕ → Mask V) (a : ℕ) (ha : 1 ≤ a ∧ a ≤ h) (C U : Mask V) (k j : ℕ) (hk : k ≤ b) :
      Route d W r 0 P (C,U) [.cut W C (P a) U k j hk]
        ((d.materialize (Indexed.cup C (d.chooseCut W C (P a) U k j).val)).val,
         (d.materialize (Indexed.diff U (P a))).val) [reading r 0 a,cut k j]
  | branch {r : Bool} {i : ℕ} (z : Node h b i) (P : ℕ → Mask V) {x y : State V} {l : List (Request V h b)}
      {A : List Job} (body : Route d W false i (z.run d W (P z.a) x).val x l y A) :
      Route d W r (i+1) P x (.branch z W (P z.a) x :: l) y (([reading r (i+1) z.a] ++ selects z ++ paint z) ++ A)
  | seq {u : Bool} {i : ℕ} {P : ℕ → Mask V} {x y z : State V} {l r : List (Request V h b)}
      {A B : List Job} (left : Route d W u i P x l y A) (right : Route d W u i P y r z B) :
      Route d W u i P x (l++r) z (A++B)

theorem route {i : ℕ} {W : Mask V} {P : ℕ → Mask V} {x y : State V}
    {L : List (Request V h b)} (f : Flow d W i P x L y) (r : Bool) :
    ∃ A, Route d W r i P x L y A := by
  induction f generalizing r with
  | still i P x => exact ⟨_,.still i P x⟩
  | cut P a ha C U k j hk => exact ⟨_,.leaf P a ha C U k j hk⟩
  | branch z P _ ih =>
    obtain ⟨_,b⟩ := ih false
    exact ⟨_,.branch z P b⟩
  | seq _ _ il ir =>
    obtain ⟨_,l⟩ := il r
    obtain ⟨_,m⟩ := ir r
    exact ⟨_,.seq l m⟩

omit [DecidableEq V] [Fintype V] in
theorem retire_price (d : Indexed.Data V) :
    64+36*d.vs.length + retireTime d ≤ 200*(updateCost d + (12*d.vs.length+2)) := by
  simp only [retireTime,gateTime,LinkGate.cost,transfer,LinkProject.copyTime,updateCost]
  omega

set_option maxHeartbeats 1500000 in
theorem execute {i : ℕ} {W : Mask V} {P : ℕ → Mask V} {x y : State V} {L : List (Request V h b)}
    (k : Setup q M key d) (hh : h ≤ q) (hb : b ≤ q) (hs : (d.card W).val = h)
    (hw : BankAt M key W (14*q)) (hx : Held q M key x)
    {root : Bool} {A : List Job} (src : Source q M key W i root P)
    (flow : Route d W root i P x L y A) :
    ∃ N, Trace q key d M N x L y ∧ Finished q i key d M N y ∧
      Batch q h b d M N A (200*total (WalkRun.price d) L) := by
  have hq := k.hq
  have hn := k.hn
  have hd := k.hd
  have hv := k.hv
  have hqq := Nat.le_mul_of_pos_left q hq
  induction flow generalizing M with
  | still i P x => exact ⟨M,.still _ _,⟨k,.refl _ _ _,.refl _ _ _,hx⟩,Batch.skip⟩
  | leaf P a ha C U p j small =>
    obtain ⟨H,l,r₀⟩ := get (h:=h) (b:=b) k hw src ha.1 (ha.2.trans hh)
    have st := hx.frame hn (l.frame.keep (.inl le_rfl))
    have w := hw.frame hn.lt (l.frame.keep (.inl (by omega)))
    obtain ⟨R,N,t,u,g⟩ := remove (h:=h) l.output hb w st l.result small j
    refine ⟨N,.cut small l t u,⟨⟨hd,hn,hv,u.words,u.graph⟩,
      (l.frame.keep (.inl (by omega))).trans ((t.keep.sub le_rfl (by omega)).trans u.keep),
      (l.frame.keep (.inr (by unfold slot; omega))).trans
        ((t.keep.sub (by unfold slot stride; omega) le_rfl).trans
          (u.high.sub (by unfold slot; omega) le_rfl)),u.state⟩,((Batch.step r₀).seq (Batch.step g)).mono ?_⟩
    have := retire_price d
    simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,WalkRun.price]
    omega
  | @branch root i z P x y r A body ih =>
    obtain ⟨ha,ha',hi,sz⟩ := z.fields
    obtain ⟨H,l,r₀⟩ := get (h:=h) (b:=b) k hw src ha (ha'.trans hh)
    have st := hx.frame hn (l.frame.keep (.inl le_rfl))
    have w := hw.frame hn.lt (l.frame.keep (.inl (by omega)))
    obtain ⟨R,t,sel⟩ := choose z l.output w st l.result hh hb hs.le
    obtain ⟨B,c⟩ := Shade.color hd hn hv t.output.hm t.output.hg t.result
      (hi.le.trans hh) (sz.trans hh) ha (ha'.trans hh) z.label
    have low := (l.frame.keep (.inl le_rfl)).trans
      (t.low.trans (c.low.sub le_rfl (by unfold slot; omega)))
    have w' := hw.frame hn.lt (low.sub le_rfl (by omega))
    have st' := hx.frame hn (low.sub (by omega) le_rfl)
    have sub : Source q B key W i false (z.run d W (P z.a) x).val := by
      rw [z.agrees]
      exact .inner (hi.le.trans hh) c.labels
    obtain ⟨N,tail,f,inner⟩ := ih ⟨hd,hn,hv,c.words,c.graph⟩ w' st' sub
    have fit : z.size ≤ d.vs.length := by
      apply sz.trans
      rw [← hs,Indexed.Data.val_card]
      exact (List.length_filter_le _ _)
    refine ⟨N,.branch z l t c fit tail,⟨f.output,(low.sub le_rfl (by omega)).trans f.keep,
      ?_,f.state⟩,?_⟩
    · exact (l.frame.keep (.inr (by unfold slot; omega))).trans
        ((t.high.sub (by unfold slot; omega) le_rfl).trans
          (c.high.trans (f.high.sub (by unfold slot; rw [Nat.succ_mul i q]; omega) le_rfl)))
    · have coin := price (W:=W) (L:=P z.a) (x:=x) z fit
      refine ((((Batch.step r₀).seq sel).seq (prepare z hv hh c)).seq inner).mono ?_
      simp only [total,List.map_cons,List.sum_cons,WalkRun.price,Nat.mul_add]
      simp only [selection] at coin ⊢
      omega
  | seq _ _ left right =>
    obtain ⟨R,t,c,go⟩ := left k hw hx src
    have w := hw.frame hn.lt (c.keep.sub le_rfl (by omega))
    obtain ⟨N,r,z,last⟩ := right c.output w c.state (src.frame hn hq c.high)
    refine ⟨N,.seq t r,⟨z.output,c.keep.trans z.keep,c.high.trans z.high,z.state⟩,(go.seq last).mono ?_⟩
    simp only [total,List.map_append,List.sum_append,Nat.mul_add,le_refl]

end DFVS.Flat.WalkISA
