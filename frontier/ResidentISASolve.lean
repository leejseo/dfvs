import ResidentISARun

/-! # Standalone executions from an active graph and its resident banks -/
namespace DFVS.Flat.ResidentISA
open Cslib.WordRAM
open Slots (width Words BankAt)
open Indexed (Mask)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W C L T U : Mask V}
  {q w h b D p s j : ℕ} {M N : Mem}

def initial (M : Mem) (d : Indexed.Data V) (q h b D s j p : ℕ) : Data 108 :=
  ⟨fun i => if i = 94 then q else if i = 95 then d.vs.length else if i = 96 then d.es.length else
    if i = 97 then width q else if i = 98 then 2*2^width q else if i = 99 then h else
    if i = 100 then b else if i = 101 then D else if i = 102 then s else if i = 103 then j else
    if i = 104 then p else 0,M⟩

set_option maxHeartbeats 900000 in
theorem bounded (hv : d.vol ≤ q) (hh : h ≤ q) (hb : b ≤ q) (hp : p ≤ q)
    (hm : Words (width q) M) (hw : width q + 2 ≤ w)
    (hd : Fits w D) (hs : Fits w s) (hj : Fits w j) :
    (initial M d q h b D s j p).Bounded w := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw₀ : width q ≤ w := by omega
  have hi := (NetMasks.room hq).mono hw₀
  have he : Fits w (width q) := Fits.mono Nat.lt_two_pow_self hw₀
  have hc : Fits w (2*2^width q) := by
    apply Fits.mono _ hw
    change 2*2^width q < 2^(width q+2)
    rw [pow_add]
    have : 0 < 2^width q := pow_pos (by decide) _
    omega
  refine ⟨?_,fun i => (hm i).mono hw₀⟩
  intro i
  unfold Indexed.Data.vol at hv
  simp only [initial]
  have hq' : Fits w q := hi.of_le (by omega)
  have hn : Fits w d.vs.length := hq'.of_le (by omega)
  have ha : Fits w d.es.length := hq'.of_le (by omega)
  have h₁ := hq'.of_le hh
  have h₂ := hq'.of_le hb
  have h₃ := hq'.of_le hp
  have h₀ := fits_zero w
  split_ifs <;> assumption

variable [Fintype V] [DecidableEq V]

theorem solveGate (k : MaskLoad.Setup q M key d) (i : GateResident.Inputs q M key W C L T)
    (hh : h ≤ q) (hb : b ≤ q) (hw : width q + 2 ≤ w)
    (hi : GateMachine.bits q (h+b) j ≤ w) (hd : Fits w D) (hs : Fits w s) :
    let y := initial M d q h b D s j 0
    ∃ z n, y.Bounded w ∧ Run true w y z n ∧
      MaskLoad.Setup q z.mem key d ∧ Slots.Keep M z.mem (Slots.stride q) (42*(q*q)) ∧
      BankAt z.mem key (d.traceChoice W C L T h b D s j).val 0 ∧
      n+1 ≤ 2580*(d.traceChoice W C L T h b D s j).time := by
  let y := initial M d q h b D s j 0
  have a : Request y d q h b D s j := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  have hj := ((GateMachine.rank_fit q (h+b) j).mono hi).of_le (show j ≤ j+1 by omega)
  have hy : y.Bounded w := bounded k.hv hh hb (Nat.zero_le _) k.hm hw hd hs hj
  have fit : D+s ≤ h+b → GateMachine.bits q (D+s) j ≤ w := by
    unfold GateMachine.bits GateMachine.digits at hi ⊢
    omega
  obtain ⟨N,e⟩ := GateResident.execute k i hh hb D s j
  obtain ⟨z,n,r,m,l⟩ := traceChoice a k hh hb (by omega) hy rfl fit i.t e
  subst N
  exact ⟨z,n,hy,r,e.output,e.keep,e.result,l⟩

theorem solveCut (k : MaskLoad.Setup q M key d) (hp : p ≤ q)
    (hw : width q + 2 ≤ w) (hj : Fits w j)
    (hW : BankAt M key W (14*q)) (hC : BankAt M key C (20*q))
    (hU : BankAt M key U (21*q)) (hL : BankAt M key L (22*q)) :
    let y := initial M d q 0 0 0 0 j p
    ∃ z n, y.Bounded w ∧ Run false w y z n ∧
      MaskLoad.Setup q z.mem key d ∧ Slots.Keep M z.mem (Slots.stride q) (42*(q*q)) ∧
      BankAt z.mem key (d.chooseCut W C L U p j).val 0 ∧
      n+1 ≤ 2580*(d.chooseCut W C L U p j).time := by
  let y := initial M d q 0 0 0 0 j p
  have a : CutRequest y d q p j := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  have hy : y.Bounded w := bounded k.hv (Nat.zero_le _) (Nat.zero_le _) hp k.hm hw
    (fits_zero _) (fits_zero _) hj
  obtain ⟨N,e⟩ := Pool.execute k.hd k.hn k.hv hp k.hm k.hg W C L U j
  obtain ⟨z,n,r,m,l⟩ := chooseCut a k hp (by omega) hy hW hC hU hL e
  subst N
  exact ⟨z,n,hy,r,⟨k.hd,k.hn,k.hv,e.words,e.graph⟩,e.keep,e.result,l⟩

end DFVS.Flat.ResidentISA
