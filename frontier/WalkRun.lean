import WalkUpdate
import WalkSelect

/-! # Running all graph queries from a ticket in order -/
namespace DFVS.Flat.WalkRun
open WalkCalls (Request Node total ticket debit Flow)
open WalkState (Held Updated updateCost)
open Slots (BankAt GraphAt Keep Words width stride)
open Induce (Mem)
open Indexed (Mask State)
open Shade (slot)
open WalkBlock (Source Read)
open MaskLoad (Setup)
open RamTicket (prepare)

variable {V : Type} [DecidableEq V] [Fintype V] {h b q : ℕ} {d : Indexed.Data V}
  {key : V → ℕ} {M N : Mem}

def price (d : Indexed.Data V) : Request V h b → ℕ
  | .cut W C S U k j _ => CutLoad.charge d W C S U k j + updateCost d + (12*d.vs.length+2)
  | .branch z W L x => z.price d W L x

theorem price_le (hd : d.Valid) (u : Request V h b) : price d u ≤ 30*debit d u := by
  cases u with
  | cut W C S U k j _ =>
    have := CutLoad.charge_le hd W C S U k j
    simp only [price,debit,(WalkState.update_eq d).1]
    omega
  | branch z W L x => exact z.price_le d W L x hd

theorem total_le (hd : d.Valid) (L : List (Request V h b)) :
    total (price d) L ≤ 30*total (debit d) L := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons u us ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (price_le hd u) ih

def charge (d : Indexed.Data V) (W : Mask V) (r : Branch h b) :=
  let L := (ticket d W r).requests
  (d.run (prepare r.1).val W r.2).time - total (debit d) L +
    total (price d) L

theorem charge_le (hd : d.Valid) (W : Mask V) (r : Branch h b) :
    charge d W r ≤ 30*(d.run (prepare r.1).val W r.2).time := by
  have := (ticket d W r).paid
  have := total_le hd (ticket d W r).requests
  simp only [charge]
  omega

structure Finished (q i : ℕ) (key : V → ℕ) (d : Indexed.Data V)
    (M N : Mem) (y : State V) : Prop where
  output : Setup q N key d
  keep : Keep M N (stride q) (20*q)
  high : Keep M N (slot q i) (42*(q*q))
  state : Held q N key y

inductive Trace (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) :
    Mem → Mem → State V → List (Request V h b) → State V → Prop where
  | still (M : Mem) (x : State V) : Trace q key d M M x [] x
  | cut {M H P N : Mem} {W C L U : Mask V} {a k j : ℕ} (hk : k ≤ b)
      (load : Read q 0 a M H key d L)
      (query : CutLoad.Chosen q H P key d W C L U k j)
      (copy : Updated q P N key d (C,U) L (d.chooseCut W C L U k j).val) :
      Trace q key d M N (C,U) [.cut W C L U k j hk]
        (WalkState.next d (C,U) L (d.chooseCut W C L U k j).val)
  | branch {M H P B N : Mem} {i : ℕ} (z : Node h b i) {W L : Mask V} {x y : State V}
      {r : List (Request V h b)}
      (load : Read q (i+1) z.a M H key d L)
      (query : WalkSelect.Chosen z q H P key d W L x)
      (color : Shade.Colored q i P B key d (z.selected d W L x) z.a z.label)
      (fits : z.size ≤ d.vs.length)
      (body : Trace q key d B N x r y) :
      Trace q key d M N x (.branch z W L x :: r) y
  | seq {M P N : Mem} {x y z : State V} {l r : List (Request V h b)}
      (left : Trace q key d M P x l y) (right : Trace q key d P N y r z) :
      Trace q key d M N x (l++r) z

set_option maxHeartbeats 1500000 in
theorem execute {i : ℕ} {W : Mask V} {P : ℕ → Mask V} {x y : State V} {L : List (Request V h b)}
    (k : Setup q M key d) (hh : h ≤ q) (hb : b ≤ q) (hs : (d.card W).val = h)
    (hw : BankAt M key W (14*q)) (hx : Held q M key x)
    (src : Source q M key W i P) (flow : Flow d W i P x L y) :
    ∃ N, Trace q key d M N x L y ∧ Finished q i key d M N y := by
  have hq := k.hq
  have hn := k.hn
  have hd := k.hd
  have hv := k.hv
  have hqq := Nat.le_mul_of_pos_left q hq
  induction flow generalizing M with
  | still i P x => exact ⟨M,.still _ _,k,.refl _ _ _,.refl _ _ _,hx⟩
  | cut P a ha C U p j small =>
    obtain ⟨H,l⟩ := WalkBlock.get k hw src ha.1 (ha.2.trans hh)
    have st := hx.frame hn (l.frame.keep (.inl le_rfl))
    have w := hw.frame hn.lt (l.frame.keep (.inl (by omega)))
    obtain ⟨R,r⟩ := Pool.execute hd hn hv (small.trans hb) l.output.hm l.output.hg W C (P a) U j
    have t := CutLoad.choose l.output w st.deleted st.active l.result r
    have keep := t.keep.sub (s:=20*q) (t:=23*q) (by unfold stride; omega) (by omega)
    have st' := st.frame hn (keep.sub le_rfl (by omega))
    have block := l.result.frame hn.lt (keep.sub (by omega) (by omega))
    obtain ⟨N,u⟩ := WalkState.update hd hn hv r.words r.graph st' r.result block
    exact ⟨N,.cut small l t u,⟨hd,hn,hv,u.words,u.graph⟩,
      (l.frame.keep (.inl (by omega))).trans ((t.keep.sub le_rfl (by omega)).trans u.keep),
      (l.frame.keep (.inr (by unfold slot; omega))).trans
        ((t.keep.sub (by unfold slot stride; omega) le_rfl).trans
          (u.high.sub (by unfold slot; omega) le_rfl)),u.state⟩
  | @branch i z P x y r body ih =>
    obtain ⟨ha,ha',hi,sz⟩ := z.fields
    obtain ⟨H,l⟩ := WalkBlock.get k hw src ha (ha'.trans hh)
    have st := hx.frame hn (l.frame.keep (.inl le_rfl))
    have w := hw.frame hn.lt (l.frame.keep (.inl (by omega)))
    obtain ⟨R,t⟩ := WalkSelect.choose z l.output w st l.result hh hb hs.le
    obtain ⟨B,c⟩ := Shade.color hd hn hv t.output.hm t.output.hg t.result
      (hi.le.trans hh) (sz.trans hh) ha (ha'.trans hh) z.label
    have low := (l.frame.keep (.inl le_rfl)).trans
      (t.low.trans (c.low.sub le_rfl (by unfold slot; omega)))
    have w' := hw.frame hn.lt (low.sub le_rfl (by omega))
    have st' := hx.frame hn (low.sub (by omega) le_rfl)
    have sub : Source q B key W i (z.run d W (P z.a) x).val := by
      rw [z.agrees]
      exact .inner (hi.le.trans hh) c.labels
    obtain ⟨N,tail,f⟩ := ih ⟨hd,hn,hv,c.words,c.graph⟩ w' st' sub
    have fit : z.size ≤ d.vs.length := by
      apply sz.trans
      rw [← hs,Indexed.Data.val_card]
      exact (List.length_filter_le _ _)
    refine ⟨N,.branch z l t c fit tail,f.output,(low.sub le_rfl (by omega)).trans f.keep,
      ?_,f.state⟩
    exact (l.frame.keep (.inr (by unfold slot; omega))).trans
      ((t.high.sub (by unfold slot; omega) le_rfl).trans
        (c.high.trans (f.high.sub (by unfold slot; rw [Nat.succ_mul i q]; omega) le_rfl)))
  | seq _ _ left right =>
    obtain ⟨R,t,c⟩ := left k hw hx src
    have w := hw.frame hn.lt (c.keep.sub le_rfl (by omega))
    obtain ⟨N,r,z⟩ := right c.output w c.state (src.frame hn hq c.high)
    exact ⟨N,.seq t r,z.output,c.keep.trans z.keep,c.high.trans z.high,z.state⟩

end DFVS.Flat.WalkRun
