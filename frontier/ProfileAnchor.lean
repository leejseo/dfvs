import ProfileScore

/-! # The nested level and layer loops of the score program -/
namespace DFVS.Flat.ProfileScore
open Cslib.WordRAM Finset
open Induce (Mem)
open RamTicket (wordBits tower_fits score_fits level_bound)

variable {w h b z n i r : ℕ} {p : Profile h b} {M : Mem}

theorem prefix_le (p : Profile h b) (r i : ℕ) {j : ℕ} (hj : j ≤ p.H) :
    anchor j r p.w i ≤ h := by
  refine (anchor_antitone j r p.w (Nat.zero_le i)).trans ?_
  rw [anchor_zero]
  exact (sum_le_sum_of_subset (Icc_subset_Icc_right hj)).trans_eq p.sw

theorem anchorPrefix (x : Bank) (hw : wordBits h b ≤ w)
    (hb : Fits w (x.base+p.H)) (rows : ProfileParse.Rows x.mem x.base z p)
    (hh : x.H = p.H) (hu : x.u = period i) (ht : x.target = x.r%x.u)
    (hj : x.j = 0) (hs : x.s = 0) (hn : n ≤ p.H) :
    ∃ a t, t ≤ 9*n ∧ Run w 10 x 10
      {x with j := n, s := anchor n x.r p.w i, tmp := a} t := by
  induction n with
  | zero =>
    rw [show anchor 0 x.r p.w i = 0 by simp [anchor]]
    refine ⟨x.tmp,0,le_rfl,?_⟩
    have e : {x with j := 0, s := 0, tmp := x.tmp} = x := by
      cases x; simp_all only
    rw [e]
    exact .refl _
  | succ n ih =>
    obtain ⟨a,t,f,go⟩ := ih (by omega)
    let y := {x with j := n, s := anchor n x.r p.w i, tmp := a}
    have fe : Fits w (n+1) := hb.of_le (by omega)
    have hn' : n ≠ x.H := by omega
    have ht' : anchor (n+1) x.r p.w i = anchor n x.r p.w i +
        if (n+1)%x.u = x.target then p.w (n+1) else 0 := by
      rw [ht,hu,anchor,upto_succ]
      rfl
    rw [ht']
    by_cases hit : (n+1)%x.u = x.target
    · rw [if_pos hit]
      have he := rows.width (n+1) (by omega) hn
      have hf : Fits w (anchor n x.r p.w i + x.mem (x.base+(n+1-1))) := by
        rw [he]
        rw [if_pos hit] at ht'
        exact RadixStep.small hw ((ht'.ge.trans (prefix_le p x.r i hn)).trans (by omega))
      have step := matchRow y hn' fe (fe.of_le (Nat.mod_le _ _)) hit
        (fe.of_le (Nat.sub_le _ _)) (hb.of_le (by change x.base+(n+1-1) ≤ _; omega)) hf
      rw [← he]
      exact ⟨_,t+9,by omega,go.trans step⟩
    rw [if_neg hit,add_zero]
    exact ⟨_,t+5,by omega,go.trans (skipRow y hn' fe (fe.of_le (Nat.mod_le _ _)) hit)⟩

def partialCost (p : Profile h b) (r i : ℕ) :=
  ∑ j ∈ range i, tower j * anchor p.H r p.w j

theorem partial_fits (p : Profile h b) (r : ℕ) (hw : wordBits h b ≤ w)
    (hi : i ≤ levels p.H) : Fits w (partialCost p r i) := by
  have hf : Fits w (anchorCost p.H p.w r) := Fits.mono (score_fits p r) hw
  exact hf.of_le (sum_le_sum_of_subset (range_mono hi))

structure Level (x y : Bank) (p : Profile h b) (i : ℕ) : Prop where
  mem : y.mem = x.mem
  base : y.base = x.base
  H : y.H = p.H
  r : y.r = x.r
  win : y.win = x.win
  low : y.low = x.low
  index : y.i = i
  power : y.t = tower i
  back : y.prev = period (i-1)
  sum : y.total = partialCost p x.r i

set_option maxHeartbeats 800000 in
theorem levelPrefix (x : Bank) (hw : wordBits h b ≤ w)
    (hb : Fits w (x.base+p.H)) (rows : ProfileParse.Rows x.mem x.base z p)
    (hh : x.H = p.H) (hi : i ≤ levels p.H) :
    ∃ y t, Level x y p i ∧ t ≤ 4+i*(12+9*p.H) ∧ Run w 0 x 4 y t := by
  induction i with
  | zero =>
    exact ⟨{x with i := 0,t := 1,prev := 1,total := 0},4,⟨rfl,rfl,hh,rfl,rfl,rfl,rfl,rfl,rfl,by simp [partialCost]⟩,
      by omega,beginCandidate x⟩
  | succ i ih =>
    obtain ⟨y,t,e,le,go⟩ := ih (by omega)
    have hu : y.t*y.t = period i := by rw [e.power,period,sq]
    have hd : period i < p.H := lt_of_not_ge fun h => (Nat.not_succ_le_self _ (hi.trans (levels_le h)))
    have fu : Fits w (y.t*y.t) := hb.of_le (by rw [hu]; omega)
    have start := openLevel y fu (by rw [hu,e.H]; exact hd)
      (fu.of_le (Nat.mod_lt _ (by rw [hu]; exact period_pos i)).le)
    let v := {y with u := y.t*y.t, target := y.r%(y.t*y.t), j := 0, s := 0}
    have row : ProfileParse.Rows y.mem y.base z p := by rw [e.mem,e.base]; exact rows
    obtain ⟨a,k,lk,scan⟩ := anchorPrefix v (i := i) (n := p.H) hw
      (by change Fits w (y.base+p.H); rw [e.base]; exact hb) row e.H hu rfl rfl rfl le_rfl
    let u := {v with j := p.H, s := anchor p.H y.r p.w i, tmp := a}
    have fs : y.total+y.t*anchor p.H y.r p.w i = partialCost p x.r (i+1) := by
      rw [e.sum,e.power,e.r,partialCost,partialCost,sum_range_succ]
    have ft : 1 <<< y.t = tower (i+1) := by rw [e.power,RadixStep.power_value,tower_succ]
    have fs' := partial_fits p x.r hw hi
    rw [← fs] at fs'
    have endrow := closeRow u e.H.symm (fs'.of_le (Nat.le_add_left _ _)) fs'
      (by change Fits w (1 <<< y.t); rw [ft]; exact Fits.mono (tower_fits p hi).1 hw)
      (RadixStep.small hw (by change y.i+1 ≤ _; rw [e.index]; have := level_bound p; omega))
    refine ⟨{u with i := u.i+1, t := 1 <<< u.t, prev := u.u, total := u.total+u.t*u.s, s := u.t*u.s},
      t+5+k+7,⟨e.mem,e.base,e.H,e.r,e.win,e.low,congrArg Nat.succ e.index,ft,hu,fs⟩,
      ?_,((go.trans start).trans scan).trans endrow⟩
    rw [Nat.succ_mul]
    omega

theorem candidate (x : Bank) (hw : wordBits h b ≤ w)
    (hb : Fits w (x.base+p.H)) (rows : ProfileParse.Rows x.mem x.base z p)
    (hh : x.H = p.H) :
    ∃ y t, Level x y p (levels p.H) ∧ t ≤ 7+levels p.H*(12+9*p.H) ∧ Run w 0 x 26 y t := by
  obtain ⟨y,t,e,le,go⟩ := levelPrefix x hw hb rows hh le_rfl
  have hu : y.t*y.t = period (levels p.H) := by rw [e.power,period,sq]
  have stop := finishLevel y (w := w)
    (by rw [hu]; exact Fits.mono (tower_fits p le_rfl).2 hw)
    (by rw [hu,e.H]; exact not_lt.mpr (le_period_levels _))
  exact ⟨{y with u := y.t*y.t},t+3,⟨e.mem,e.base,e.H,e.r,e.win,e.low,e.index,e.power,e.back,e.sum⟩,by omega,
    go.trans stop⟩

end DFVS.Flat.ProfileScore
