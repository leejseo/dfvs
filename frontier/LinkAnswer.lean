import LinkSelector

/-! # Whole-memory and time guarantees for the linked terminal selector -/
namespace DFVS.Flat.LinkSelect
open Cslib.WordRAM
open Link (At)
open Slots (width Words)
open Indexed (Mask diff)
open GateMachine (bits)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W C L T : Mask V}
  {y z : Data 92} {q p s w j : ℕ} {M N : Mem}

def size (q p j : ℕ) := max (width q+2) (bits q p j)

def initial (d : Indexed.Data V) (q p s j : ℕ) (M : Mem) : Data 92 :=
  ⟨fun i => if i = 76 then s else if i = 77 then p else if i = 78 then j else
    if i = 87 then q else if i = 88 then d.vs.length else if i = 89 then d.es.length else
    if i = 90 then width q else if i = 91 then 2*2^width q else 0,M⟩

theorem raw (d : Indexed.Data V) (q p s j : ℕ) (M : Mem) :
    Raw (initial d q p s j M) d q p s j := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem bounded (hv : d.vol ≤ q) (hp : p ≤ 2*q) (hs : s ≤ p)
    (hm : Words (width q) M) (hw : size q p j ≤ w) :
    (initial d q p s j M).Bounded w := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have l : width q + 2 ≤ w := le_trans (le_max_left _ _) hw
  have hw₀ : width q ≤ w := by omega
  have hi := (NetMasks.room hq).mono hw₀
  have hj := (GateMachine.rank_fit q p j).mono (le_trans (le_max_right _ _) hw)
  have he : Fits w (width q) := Fits.mono Nat.lt_two_pow_self hw₀
  have hc : Fits w (2*2^width q) := by
    apply Fits.mono _ l
    change 2*2^width q < 2^(width q+2)
    rw [pow_add]
    have : 0 < 2^width q := pow_pos (by decide) _
    omega
  refine ⟨?_,fun i => (hm i).mono hw₀⟩
  intro i
  unfold Indexed.Data.vol at hv
  simp only [initial]
  split_ifs <;> first | exact he | exact hc | exact hj.of_le (by omega) | exact hi.of_le (by omega)

variable [Fintype V] [DecidableEq V]

def time (d : Indexed.Data V) (W C L T : Mask V) (p s j : ℕ) :=
  1290*(d.select T (d.test W (diff L C) T p s) j).time

theorem linked (a : Raw y d q p s j) (hv : d.vol ≤ q) (hp : p ≤ 2*q)
    (hw : bits q p j ≤ w) (hy : y.Bounded w) (hm : Words (width q) y.mem)
    (e : GateResident.Selected q y.mem N key d W C L T p s j) :
    ∃ z n, Runs w full ⟨0,y⟩ ⟨0+selector.size,z⟩ n ∧ z.mem = N ∧
      Slots.BankAt N key (d.select T (d.test W (diff L C) T p s) j).val 0 ∧
      step w full ⟨0+selector.size,z⟩ = .halt 1 ∧ n+1 ≤ time d W C L T p s j := by
  have h : At full 0 (selector.code 0 ++ [.halt 86]) := At.whole _
  obtain ⟨z,n,r,mem,f,v,le⟩ := run h.left a hv hp hw hy hm e
  have last := h.right.single
  rw [selector.length] at last
  refine ⟨z,n,r,mem,v,(step_halt (s := ⟨0+selector.size,z⟩) last).trans
    (congrArg Outcome.halt f),?_⟩
  have := GateMachine.cost_le d W (diff L C) T p s j
  unfold time
  omega

theorem solve (k : MaskLoad.Setup q M key d) (i : GateResident.Inputs q M key W C L T)
    (hp : p ≤ 2*q) (hs : s ≤ p) (hw : size q p j ≤ w) :
    ∃ z n, Runs w full ⟨0,initial d q p s j M⟩ ⟨0+selector.size,z⟩ n ∧
      GateMachine.Computed q M z.mem key d W (diff L C) T p s j ∧
      Slots.BankAt z.mem key (d.select T (d.test W (diff L C) T p s) j).val 0 ∧
      Executes w full ⟨0,initial d q p s j M⟩ 1 (n+1) ∧ n+1 ≤ time d W C L T p s j := by
  obtain ⟨N,e⟩ := GateMachine.execute k.hd k.hn k.hv hp hs k.hm k.hg W (diff L C) T j
  have x := GateResident.select k i e
  obtain ⟨z,n,r,mem,v,last,le⟩ := linked (raw d q p s j M) k.hv hp
    (le_trans (le_max_right _ _) hw) (bounded k.hv hp hs k.hm hw) k.hm x
  exact ⟨z,n,r,mem.symm ▸ e,mem.symm ▸ v,Executes.of_runs r (Executes.halt last),le⟩

end DFVS.Flat.LinkSelect
