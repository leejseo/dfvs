import RegionStage
import DFVS.RamDivide

/-! # The two boundary scans and the masks of a split round -/

namespace DFVS.Flat.RegionBanks
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words GraphAt Keep width stride BankAt)
open Indexed (Mask cup diff capM)
open RegionStage

variable {V : Type} [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ}
  {M N : Mem} {q : ℕ}

def charge (d : Indexed.Data V) := 204*d.vs.length+30*d.es.length+48

def cut (d : Indexed.Data V) (R Y : Mask V) := cup (d.boundary R).val (d.boundary Y).val

structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (S B R Y : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  time : charge d ≤ 32*((d.boundary R).time+(d.boundary Y).time+7*(2*d.vs.length+1)+9)
  trace : Trace q key d M N (charge d)
  inputs : BankAt N key R 0 ∧ BankAt N key Y q ∧ BankAt N key S (2*q) ∧ BankAt N key B (3*q)
  result :
    let K := cut d R Y
    let b := base q
    BankAt N key (d.boundary R).val b ∧
    BankAt N key (d.boundary Y).val (b+q) ∧
    BankAt N key K (b+2*q) ∧
    BankAt N key (cup S K) (b+3*q) ∧
    BankAt N key (diff (capM B R) K) (b+5*q) ∧
    BankAt N key (diff (diff B Y) K) (b+6*q) ∧
    BankAt N key (diff (diff B R) K) (b+7*q) ∧
    BankAt N key (diff (capM B Y) K) (b+8*q) ∧
    BankAt N key (diff (capM B (diff Y R)) K) (b+9*q)

omit [DecidableEq V] in
private theorem equalities (K B R Y : Mask V) :
    capM (diff B K) R = diff (capM B R) K ∧
    diff (diff B K) Y = diff (diff B Y) K ∧
    diff (diff B K) R = diff (diff B R) K ∧
    capM (diff B K) Y = diff (capM B Y) K ∧
    diff (capM (diff B K) Y) R = diff (capM B (diff Y R)) K := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> funext v <;>
    simp only [capM,diff] <;> cases B v <;> cases K v <;> cases R v <;> cases Y v <;> rfl

set_option maxHeartbeats 1500000 in
theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (S B R Y : Mask V) :
    ∃ N, Computed q M N key d S B R Y := by
  have low := lower (lt_of_lt_of_le (Nat.succ_pos _) hv : 0 < q)
  obtain ⟨M0,h0⟩ := send (i := 0) hd hn hv hm hg R (by omega)
  have a0 := h0.output
  obtain ⟨M1,h1⟩ := send (i := q) hd hn hv h0.words h0.graph Y (by omega)
  have a0 := h1.carry hn a0 (by omega)
  have a1 := h1.output
  obtain ⟨M2,h2⟩ := send (i := 2*q) hd hn hv h1.words h1.graph S (by omega)
  have a0 := h2.carry hn a0 (by omega)
  have a1 := h2.carry hn a1 (by omega)
  have a2 := h2.output
  obtain ⟨M3,h3⟩ := send (i := 3*q) hd hn hv h2.words h2.graph B (by omega)
  have a0 := h3.carry hn a0 (by omega)
  have a1 := h3.carry hn a1 (by omega)
  have a2 := h3.carry hn a2 (by omega)
  have a3 := h3.output
  obtain ⟨M4,h4⟩ := applyGate (c := base q) (Z := (d.boundary R).val)
    hd hn hv h3.words h3.graph .boundary a0 a0
    (by omega) (by omega) (by omega) (by omega) (Gates.boundary hd R)
  have a0 := h4.carry hn a0 (by omega)
  have a1 := h4.carry hn a1 (by omega)
  have a2 := h4.carry hn a2 (by omega)
  have a3 := h4.carry hn a3 (by omega)
  have a4 := h4.output
  obtain ⟨M5,h5⟩ := applyGate (c := base q+q) (Z := (d.boundary Y).val)
    hd hn hv h4.words h4.graph .boundary a1 a1
    (by omega) (by omega) (by omega) (by omega) (Gates.boundary hd Y)
  have a0 := h5.carry hn a0 (by omega)
  have a1 := h5.carry hn a1 (by omega)
  have a2 := h5.carry hn a2 (by omega)
  have a3 := h5.carry hn a3 (by omega)
  have a4 := h5.carry hn a4 (by omega)
  have a5 := h5.output
  obtain ⟨M6,h6⟩ := applyGate (c := base q+2*q) (Z := (cut d R Y))
    hd hn hv h5.words h5.graph .union a4 a5
    (by omega) (by omega) (by omega) (by omega) (Gates.diagonal (g := .union) hd _ _ (by decide))
  have a0 := h6.carry hn a0 (by omega)
  have a1 := h6.carry hn a1 (by omega)
  have a2 := h6.carry hn a2 (by omega)
  have a3 := h6.carry hn a3 (by omega)
  have a4 := h6.carry hn a4 (by omega)
  have a5 := h6.carry hn a5 (by omega)
  have a6 := h6.output
  obtain ⟨M7,h7⟩ := applyGate (c := base q+3*q) (Z := (cup S (cut d R Y)))
    hd hn hv h6.words h6.graph .union a2 a6
    (by omega) (by omega) (by omega) (by omega) (Gates.diagonal (g := .union) hd _ _ (by decide))
  have a0 := h7.carry hn a0 (by omega)
  have a1 := h7.carry hn a1 (by omega)
  have a2 := h7.carry hn a2 (by omega)
  have a3 := h7.carry hn a3 (by omega)
  have a4 := h7.carry hn a4 (by omega)
  have a5 := h7.carry hn a5 (by omega)
  have a6 := h7.carry hn a6 (by omega)
  have a7 := h7.output
  obtain ⟨M8,h8⟩ := applyGate (c := base q+4*q) (Z := (diff B (cut d R Y)))
    hd hn hv h7.words h7.graph .diff a3 a6
    (by omega) (by omega) (by omega) (by omega) (Gates.diagonal (g := .diff) hd _ _ (by decide))
  have a0 := h8.carry hn a0 (by omega)
  have a1 := h8.carry hn a1 (by omega)
  have a2 := h8.carry hn a2 (by omega)
  have a3 := h8.carry hn a3 (by omega)
  have a4 := h8.carry hn a4 (by omega)
  have a5 := h8.carry hn a5 (by omega)
  have a6 := h8.carry hn a6 (by omega)
  have a7 := h8.carry hn a7 (by omega)
  have a8 := h8.output
  obtain ⟨M9,h9⟩ := applyGate (c := base q+5*q) (Z := (capM (diff B (cut d R Y)) R))
    hd hn hv h8.words h8.graph .inter a8 a0
    (by omega) (by omega) (by omega) (by omega) (Gates.diagonal (g := .inter) hd _ _ (by decide))
  have a0 := h9.carry hn a0 (by omega)
  have a1 := h9.carry hn a1 (by omega)
  have a2 := h9.carry hn a2 (by omega)
  have a3 := h9.carry hn a3 (by omega)
  have a4 := h9.carry hn a4 (by omega)
  have a5 := h9.carry hn a5 (by omega)
  have a6 := h9.carry hn a6 (by omega)
  have a7 := h9.carry hn a7 (by omega)
  have a8 := h9.carry hn a8 (by omega)
  have a9 := h9.output
  obtain ⟨M10,h10⟩ := applyGate (c := base q+6*q) (Z := (diff (diff B (cut d R Y)) Y))
    hd hn hv h9.words h9.graph .diff a8 a1
    (by omega) (by omega) (by omega) (by omega) (Gates.diagonal (g := .diff) hd _ _ (by decide))
  have a0 := h10.carry hn a0 (by omega)
  have a1 := h10.carry hn a1 (by omega)
  have a2 := h10.carry hn a2 (by omega)
  have a3 := h10.carry hn a3 (by omega)
  have a4 := h10.carry hn a4 (by omega)
  have a5 := h10.carry hn a5 (by omega)
  have a6 := h10.carry hn a6 (by omega)
  have a7 := h10.carry hn a7 (by omega)
  have a8 := h10.carry hn a8 (by omega)
  have a9 := h10.carry hn a9 (by omega)
  have a10 := h10.output
  obtain ⟨M11,h11⟩ := applyGate (c := base q+7*q) (Z := (diff (diff B (cut d R Y)) R))
    hd hn hv h10.words h10.graph .diff a8 a0
    (by omega) (by omega) (by omega) (by omega) (Gates.diagonal (g := .diff) hd _ _ (by decide))
  have a0 := h11.carry hn a0 (by omega)
  have a1 := h11.carry hn a1 (by omega)
  have a2 := h11.carry hn a2 (by omega)
  have a3 := h11.carry hn a3 (by omega)
  have a4 := h11.carry hn a4 (by omega)
  have a5 := h11.carry hn a5 (by omega)
  have a6 := h11.carry hn a6 (by omega)
  have a7 := h11.carry hn a7 (by omega)
  have a8 := h11.carry hn a8 (by omega)
  have a9 := h11.carry hn a9 (by omega)
  have a10 := h11.carry hn a10 (by omega)
  have a11 := h11.output
  obtain ⟨M12,h12⟩ := applyGate (c := base q+8*q) (Z := (capM (diff B (cut d R Y)) Y))
    hd hn hv h11.words h11.graph .inter a8 a1
    (by omega) (by omega) (by omega) (by omega) (Gates.diagonal (g := .inter) hd _ _ (by decide))
  have a0 := h12.carry hn a0 (by omega)
  have a1 := h12.carry hn a1 (by omega)
  have a2 := h12.carry hn a2 (by omega)
  have a3 := h12.carry hn a3 (by omega)
  have a4 := h12.carry hn a4 (by omega)
  have a5 := h12.carry hn a5 (by omega)
  have a6 := h12.carry hn a6 (by omega)
  have a7 := h12.carry hn a7 (by omega)
  have a8 := h12.carry hn a8 (by omega)
  have a9 := h12.carry hn a9 (by omega)
  have a10 := h12.carry hn a10 (by omega)
  have a11 := h12.carry hn a11 (by omega)
  have a12 := h12.output
  obtain ⟨M13,h13⟩ := applyGate (c := base q+9*q) (Z := (diff (capM (diff B (cut d R Y)) Y) R))
    hd hn hv h12.words h12.graph .diff a12 a0
    (by omega) (by omega) (by omega) (by omega) (Gates.diagonal (g := .diff) hd _ _ (by decide))
  have a0 := h13.carry hn a0 (by omega)
  have a1 := h13.carry hn a1 (by omega)
  have a2 := h13.carry hn a2 (by omega)
  have a3 := h13.carry hn a3 (by omega)
  have a4 := h13.carry hn a4 (by omega)
  have a5 := h13.carry hn a5 (by omega)
  have a6 := h13.carry hn a6 (by omega)
  have a7 := h13.carry hn a7 (by omega)
  have a9 := h13.carry hn a9 (by omega)
  have a10 := h13.carry hn a10 (by omega)
  have a11 := h13.carry hn a11 (by omega)
  have a12 := h13.carry hn a12 (by omega)
  have a13 := h13.output
  have trace := h0.trace
    |>.seq h1.trace
    |>.seq h2.trace
    |>.seq h3.trace
    |>.seq h4.trace
    |>.seq h5.trace
    |>.seq h6.trace
    |>.seq h7.trace
    |>.seq h8.trace
    |>.seq h9.trace
    |>.seq h10.trace
    |>.seq h11.trace
    |>.seq h12.trace
    |>.seq h13.trace
  have keep := h0.keep
    |>.trans h1.keep
    |>.trans h2.keep
    |>.trans h3.keep
    |>.trans h4.keep
    |>.trans h5.keep
    |>.trans h6.keep
    |>.trans h7.keep
    |>.trans h8.keep
    |>.trans h9.keep
    |>.trans h10.keep
    |>.trans h11.keep
    |>.trans h12.keep
    |>.trans h13.keep
  obtain ⟨l,r,u,v,n⟩ := equalities (cut d R Y) B R Y
  rw [l] at a9
  rw [r] at a10
  rw [u] at a11
  rw [v] at a12
  rw [n] at a13
  refine ⟨M13,h13.words,h13.graph,keep,?_,?_,⟨a0,a1,a2,a3⟩,a4,a5,a6,a7,a9,a10,a11,a12,a13⟩
  · rw [Indexed.Data.time_boundary,Indexed.Data.time_boundary,charge]; omega
  · convert trace using 1
    simp [Gates.cost,Gates.pairs,Induce.diag,Publish.cost,SccReset.cost,charge]
    omega

end DFVS.Flat.RegionBanks
