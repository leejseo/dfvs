import LinkGate

/-! # The complete split masks from the resident median and saved banks

The two boundaries, their union, the updated separator and the five
regions live above the SCC scratch interval and below its old residual
workspace. In particular subsequent acyclicity tests may reuse all of
the old pivot storage without overwriting a region or the pivot mask.
-/
namespace DFVS.Flat.LinkRegions
open Cslib.WordRAM
open Link (Segment)
open Slots (width BankAt WritesIn)
open Pivot (base)
open LinkBanks (StateAt)
open Indexed (Mask cup capM diff)
open LinkGate (compute low high Addr)
open RegionBanks (cut)
open Regions (masks)

variable {V : Type} [DecidableEq V] {d : Indexed.Data V} {q k j : ℕ} {key : V → ℕ}
  {x y z : Data 48} {S B R Y : Mask V}

def time (d : Indexed.Data V) := 360*d.vs.length+60*d.es.length+420

theorem time_le (d : Indexed.Data V) (R Y : Mask V) : time d ≤ 32*Regions.prepareTime d R Y := by
  simp only [time,Regions.prepareTime,Indexed.Data.time_boundary]
  omega

structure Prepared (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (S B R Y : Mask V) : Prop where
  out : StateAt z d key q k j
  frame : WritesIn y.mem z.mem (base q+13*q) (base q+23*q)
  sep : BankAt z.mem key (masks d S B R Y).nextS (base q+16*q)
  left : BankAt z.mem key (masks d S B R Y).left (base q+18*q)
  right : BankAt z.mem key (masks d S B R Y).right (base q+19*q)
  restL : BankAt z.mem key (masks d S B R Y).restL (base q+20*q)
  restR : BankAt z.mem key (masks d S B R Y).restR (base q+21*q)
  middle : BankAt z.mem key (masks d S B R Y).nextB (base q+22*q)

def prepare :=
  ((((((((((compute .boundary (low 0) (low 0) (high 13)).seq
    (compute .boundary (low 1) (low 1) (high 14))).seq
    (compute .union (high 13) (high 14) (high 15))).seq
    (compute .union (low 7) (high 15) (high 16))).seq
    (compute .diff (low 6) (high 15) (high 17))).seq
    (compute .inter (high 17) (low 0) (high 18))).seq
    (compute .diff (high 17) (low 1) (high 19))).seq
    (compute .diff (high 17) (low 0) (high 20))).seq
    (compute .inter (high 17) (low 1) (high 21))).seq
    (compute .diff (high 21) (low 0) (high 22)))

theorem good : prepare.Good := by
  exact ((((((((((LinkGate.good .boundary (low 0) (low 0) (high 13)).seq
    (LinkGate.good .boundary (low 1) (low 1) (high 14))).seq
    (LinkGate.good .union (high 13) (high 14) (high 15))).seq
    (LinkGate.good .union (low 7) (high 15) (high 16))).seq
    (LinkGate.good .diff (low 6) (high 15) (high 17))).seq
    (LinkGate.good .inter (high 17) (low 0) (high 18))).seq
    (LinkGate.good .diff (high 17) (low 1) (high 19))).seq
    (LinkGate.good .diff (high 17) (low 0) (high 20))).seq
    (LinkGate.good .inter (high 17) (low 1) (high 21))).seq
    (LinkGate.good .diff (high 21) (low 0) (high 22)))

open private RegionBanks.equalities from RegionBanks in
set_option maxHeartbeats 1700000 in
theorem execute (s : StateAt y d key q k j) (hd : d.Valid)
    (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (a0 : BankAt y.mem key R 0) (a1 : BankAt y.mem key Y q)
    (a6 : BankAt y.mem key B (6*q)) (a7 : BankAt y.mem key S (7*q)) :
    ∃ z, prepare.RunsTo (width q) y z (time d) ∧ Prepared y z d key q k j S B R Y := by
  have lo := Pivot.low (lt_of_lt_of_le (Nat.succ_pos _) hv)
  have b0 : BankAt y.mem key R ((low 0).atQ q) := by simpa [low,Addr.atQ]
  have b1 : BankAt y.mem key Y ((low 1).atQ q) := by simpa [low,Addr.atQ]
  have b6 : BankAt y.mem key B ((low 6).atQ q) := by simpa [low,Addr.atQ]
  have b7 : BankAt y.mem key S ((low 7).atQ q) := by simpa [low,Addr.atQ]
  obtain ⟨u13,go13,h13⟩ := LinkGate.execute (Z := (d.boundary R).val) s hd hn hv
     .boundary (low 0) (low 0) (high 13) b0 b0
    (by simp [low,high,Addr.atQ]; omega) (by simp [low,high,Addr.atQ]; omega)
    (by simp [high,Addr.atQ]) (by simp [high,Addr.atQ]; omega) (Gates.boundary hd R)
  have b0 := h13.carry hn b0 (by simp [low,high,Addr.atQ]; omega)
  have b1 := h13.carry hn b1 (by simp [low,high,Addr.atQ]; omega)
  have b6 := h13.carry hn b6 (by simp [low,high,Addr.atQ]; omega)
  have b7 := h13.carry hn b7 (by simp [low,high,Addr.atQ]; omega)
  have b13 := h13.result
  obtain ⟨u14,go14,h14⟩ := LinkGate.execute (Z := (d.boundary Y).val) h13.out hd hn hv
     .boundary (low 1) (low 1) (high 14) b1 b1
    (by simp [low,high,Addr.atQ]; omega) (by simp [low,high,Addr.atQ]; omega)
    (by simp [high,Addr.atQ]) (by simp [high,Addr.atQ]; omega) (Gates.boundary hd Y)
  have b0 := h14.carry hn b0 (by simp [low,high,Addr.atQ]; omega)
  have b1 := h14.carry hn b1 (by simp [low,high,Addr.atQ]; omega)
  have b6 := h14.carry hn b6 (by simp [low,high,Addr.atQ]; omega)
  have b7 := h14.carry hn b7 (by simp [low,high,Addr.atQ]; omega)
  have b13 := h14.carry hn b13 (by simp [high,Addr.atQ]; omega)
  have b14 := h14.result
  obtain ⟨u15,go15,h15⟩ := LinkGate.execute (Z := cut d R Y) h14.out hd hn hv
     .union (high 13) (high 14) (high 15) b13 b14
    (by simp [high,Addr.atQ]; omega) (by simp [high,Addr.atQ]; omega)
    (by simp [high,Addr.atQ]) (by simp [high,Addr.atQ]; omega) (Gates.diagonal (g := .union) hd _ _ (by decide))
  have b0 := h15.carry hn b0 (by simp [low,high,Addr.atQ]; omega)
  have b1 := h15.carry hn b1 (by simp [low,high,Addr.atQ]; omega)
  have b6 := h15.carry hn b6 (by simp [low,high,Addr.atQ]; omega)
  have b7 := h15.carry hn b7 (by simp [low,high,Addr.atQ]; omega)
  have b15 := h15.result
  obtain ⟨u16,go16,h16⟩ := LinkGate.execute (Z := cup S (cut d R Y)) h15.out hd hn hv
     .union (low 7) (high 15) (high 16) b7 b15
    (by simp [low,high,Addr.atQ]; omega) (by simp [high,Addr.atQ]; omega)
    (by simp [high,Addr.atQ]) (by simp [high,Addr.atQ]; omega) (Gates.diagonal (g := .union) hd _ _ (by decide))
  have b0 := h16.carry hn b0 (by simp [low,high,Addr.atQ]; omega)
  have b1 := h16.carry hn b1 (by simp [low,high,Addr.atQ]; omega)
  have b6 := h16.carry hn b6 (by simp [low,high,Addr.atQ]; omega)
  have b15 := h16.carry hn b15 (by simp [high,Addr.atQ]; omega)
  have b16 := h16.result
  obtain ⟨u17,go17,h17⟩ := LinkGate.execute (Z := diff B (cut d R Y)) h16.out hd hn hv
     .diff (low 6) (high 15) (high 17) b6 b15
    (by simp [low,high,Addr.atQ]; omega) (by simp [high,Addr.atQ]; omega)
    (by simp [high,Addr.atQ]) (by simp [high,Addr.atQ]; omega) (Gates.diagonal (g := .diff) hd _ _ (by decide))
  have b0 := h17.carry hn b0 (by simp [low,high,Addr.atQ]; omega)
  have b1 := h17.carry hn b1 (by simp [low,high,Addr.atQ]; omega)
  have b16 := h17.carry hn b16 (by simp [high,Addr.atQ]; omega)
  have b17 := h17.result
  obtain ⟨u18,go18,h18⟩ := LinkGate.execute (Z := capM (diff B (cut d R Y)) R) h17.out hd hn hv
     .inter (high 17) (low 0) (high 18) b17 b0
    (by simp [high,Addr.atQ]; omega) (by simp [low,high,Addr.atQ]; omega)
    (by simp [high,Addr.atQ]) (by simp [high,Addr.atQ]; omega) (Gates.diagonal (g := .inter) hd _ _ (by decide))
  have b0 := h18.carry hn b0 (by simp [low,high,Addr.atQ]; omega)
  have b1 := h18.carry hn b1 (by simp [low,high,Addr.atQ]; omega)
  have b16 := h18.carry hn b16 (by simp [high,Addr.atQ]; omega)
  have b17 := h18.carry hn b17 (by simp [high,Addr.atQ]; omega)
  have b18 := h18.result
  obtain ⟨u19,go19,h19⟩ := LinkGate.execute (Z := diff (diff B (cut d R Y)) Y) h18.out hd hn hv
     .diff (high 17) (low 1) (high 19) b17 b1
    (by simp [high,Addr.atQ]; omega) (by simp [low,high,Addr.atQ]; omega)
    (by simp [high,Addr.atQ]) (by simp [high,Addr.atQ]; omega) (Gates.diagonal (g := .diff) hd _ _ (by decide))
  have b0 := h19.carry hn b0 (by simp [low,high,Addr.atQ]; omega)
  have b1 := h19.carry hn b1 (by simp [low,high,Addr.atQ]; omega)
  have b16 := h19.carry hn b16 (by simp [high,Addr.atQ]; omega)
  have b17 := h19.carry hn b17 (by simp [high,Addr.atQ]; omega)
  have b18 := h19.carry hn b18 (by simp [high,Addr.atQ]; omega)
  have b19 := h19.result
  obtain ⟨u20,go20,h20⟩ := LinkGate.execute (Z := diff (diff B (cut d R Y)) R) h19.out hd hn hv
     .diff (high 17) (low 0) (high 20) b17 b0
    (by simp [high,Addr.atQ]; omega) (by simp [low,high,Addr.atQ]; omega)
    (by simp [high,Addr.atQ]) (by simp [high,Addr.atQ]; omega) (Gates.diagonal (g := .diff) hd _ _ (by decide))
  have b0 := h20.carry hn b0 (by simp [low,high,Addr.atQ]; omega)
  have b1 := h20.carry hn b1 (by simp [low,high,Addr.atQ]; omega)
  have b16 := h20.carry hn b16 (by simp [high,Addr.atQ]; omega)
  have b17 := h20.carry hn b17 (by simp [high,Addr.atQ]; omega)
  have b18 := h20.carry hn b18 (by simp [high,Addr.atQ]; omega)
  have b19 := h20.carry hn b19 (by simp [high,Addr.atQ]; omega)
  have b20 := h20.result
  obtain ⟨u21,go21,h21⟩ := LinkGate.execute (Z := capM (diff B (cut d R Y)) Y) h20.out hd hn hv
     .inter (high 17) (low 1) (high 21) b17 b1
    (by simp [high,Addr.atQ]; omega) (by simp [low,high,Addr.atQ]; omega)
    (by simp [high,Addr.atQ]) (by simp [high,Addr.atQ]; omega) (Gates.diagonal (g := .inter) hd _ _ (by decide))
  have b0 := h21.carry hn b0 (by simp [low,high,Addr.atQ]; omega)
  have b16 := h21.carry hn b16 (by simp [high,Addr.atQ]; omega)
  have b18 := h21.carry hn b18 (by simp [high,Addr.atQ]; omega)
  have b19 := h21.carry hn b19 (by simp [high,Addr.atQ]; omega)
  have b20 := h21.carry hn b20 (by simp [high,Addr.atQ]; omega)
  have b21 := h21.result
  obtain ⟨u22,go22,h22⟩ := LinkGate.execute (Z := diff (capM (diff B (cut d R Y)) Y) R) h21.out hd hn hv
     .diff (high 21) (low 0) (high 22) b21 b0
    (by simp [high,Addr.atQ]; omega) (by simp [low,high,Addr.atQ]; omega)
    (by simp [high,Addr.atQ]) (by simp [high,Addr.atQ]; omega) (Gates.diagonal (g := .diff) hd _ _ (by decide))
  have b16 := h22.carry hn b16 (by simp [high,Addr.atQ]; omega)
  have b18 := h22.carry hn b18 (by simp [high,Addr.atQ]; omega)
  have b19 := h22.carry hn b19 (by simp [high,Addr.atQ]; omega)
  have b20 := h22.carry hn b20 (by simp [high,Addr.atQ]; omega)
  have b21 := h22.carry hn b21 (by simp [high,Addr.atQ]; omega)
  have b22 := h22.result
  have run := (((((((((go13.seq go14).seq go15).seq go16).seq go17).seq go18).seq go19).seq go20).seq go21).seq go22)
  rw [show LinkGate.cost d .boundary +
    LinkGate.cost d .boundary +
    LinkGate.cost d .union +
    LinkGate.cost d .union +
    LinkGate.cost d .diff +
    LinkGate.cost d .inter +
    LinkGate.cost d .diff +
    LinkGate.cost d .diff +
    LinkGate.cost d .inter +
    LinkGate.cost d .diff = time d by
    simp [LinkGate.cost,SccReset.cost,Gates.cost,Gates.pairs,Induce.diag,time]; omega] at run
  obtain ⟨a,b,c,e,f⟩ := RegionBanks.equalities (cut d R Y) B R Y
  rw [a] at b18
  rw [b] at b19
  rw [c] at b20
  rw [e] at b21
  rw [f] at b22
  refine ⟨_,run,h22.out,?_,b16,b18,b19,b20,b21,b22⟩
  intro i hi
  have eq : ∀ n : ℕ, 13 ≤ n → n ≤ 22 →
      i < (high n).atQ q ∨ (high n).atQ q+q ≤ i := by
    intro n l r
    have lo := Nat.mul_le_mul_right q l
    have highBound := Nat.mul_le_mul_right q r
    simp [high,Addr.atQ]
    omega
  rw [h22.frame i (eq 22 (by decide) (by decide))]
  rw [h21.frame i (eq 21 (by decide) (by decide))]
  rw [h20.frame i (eq 20 (by decide) (by decide))]
  rw [h19.frame i (eq 19 (by decide) (by decide))]
  rw [h18.frame i (eq 18 (by decide) (by decide))]
  rw [h17.frame i (eq 17 (by decide) (by decide))]
  rw [h16.frame i (eq 16 (by decide) (by decide))]
  rw [h15.frame i (eq 15 (by decide) (by decide))]
  rw [h14.frame i (eq 14 (by decide) (by decide))]
  rw [h13.frame i (eq 13 (by decide) (by decide))]

end DFVS.Flat.LinkRegions
