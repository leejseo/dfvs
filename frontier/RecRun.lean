import RecVisits

/-! # Arbitrary recursion depth and the indexed charge -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Arg Segment At Fixed)
open Slots (Words width BankAt GraphAt Space WritesIn Keep stride Reply)
open LinkFlow (Keeps)
open Indexed (Mask Division)
open Indexed.RecControl (Answer)
open Induce (childKey)

variable {Q : Program .standard 48} {pc w a b u t q j f k : ℕ} {worker : Segment 48}
  {y z : Data 48} {i r : Fin 48} {V : Type} {key : V → ℕ} {d : Indexed.Data V}
  {x : Answer V} {p : Division V}

open Indexed.RecControl (branch task_spec)

variable {root : ℕ}

def Computes (q root : ℕ) (Q : Program .standard 48) (pc : ℕ) (worker : Segment 48)
    (j : ℕ) (key : V → ℕ) (t : Indexed.RecControl.Task V) : Prop :=
  ∀ y, Entry q j t.fuel t.k key t.d y →
    ∃ z n, Visits q root Q pc worker ⟨pc,y⟩ ⟨pc+8109,z⟩ n ∧
      n ≤ 240*t.search.time ∧ Returned q j t.fuel key t.search.val z ∧
      Keep y.mem z.mem (stride q) j

set_option maxHeartbeats 1700000 in
theorem fork (site : Sites Q pc worker) (hp : ¬Q.ReadsWidth) (t : Indexed.RecControl.Task V)
    (limit : t.k ≤ root) (c : Context q j t.fuel t.k key t.d p) (ne : t.d.vs.isEmpty ≠ true)
    (e : t.split.val = some p) (s : Planned z q j t.fuel t.k key t.d (some p))
    (start : Runs (width q) Q ⟨pc,y⟩ ⟨pc+7839,z⟩ u)
    (le : u ≤ 32+240*t.split.time) (stay : Keep y.mem z.mem (stride q) j)
    (ca : Computes q root Q pc worker (j+stride q) (Slots.subkey t key p.A) (t.child p.A p.budget))
    (cb : Computes q root Q pc worker (j+stride q) (Slots.subkey t key p.B) (t.child p.B p.budget)) :
    ∃ z n, Visits q root Q pc worker ⟨pc,y⟩ ⟨pc+8109,z⟩ n ∧
      n ≤ 240*t.search.time ∧ Returned q j t.fuel key t.search.val z ∧
      Keep y.mem z.mem (stride q) j := by
  let _ := t.ty
  let _ := t.eq
  have pos := c.pos.ne'
  let a := t.child p.A p.budget
  let b := t.child p.B p.budget
  have br : branch t = .fork ⟨t,p⟩ a b := by rw [branch,if_neg pos,if_neg ne,e]
  have spec := task_spec t
  rw [br] at spec
  obtain ⟨val,time⟩ := spec
  obtain ⟨u,_,g₁,l₁,enter,w₁,k₁⟩ := launch site c s
  rw [← Keys.child_data t p.A p.budget] at enter
  obtain ⟨v,_,g₂,l₂,retA,k₂⟩ := ca u enter
  have ready := w₁.frame c.names c.small c.size (by omega) (by omega)
    (k₂.sub c.space.above le_rfl)
  obtain ⟨x,_,g₃,l₃,visit,w₂,k₃⟩ := right site c retA ready
  rw [← Keys.child_data t p.B p.budget] at visit
  obtain ⟨r,_,g₄,l₄,retB,k₄⟩ := cb x visit
  have paired := w₂.frame c.names c.small c.size (k₄.sub c.space.above le_rfl)
  obtain ⟨z,_,g₅,l₅,done,k₅⟩ := join site hp limit c retB paired
  have go := ((((ordinary hp (start.trans g₁)).seq g₂).seq (ordinary hp g₃)).seq g₄).seq g₅
  refine ⟨z,_,go,?_,by rw [val]; exact done,?_⟩
  · have := Slots.cheap t p.A
    have := Slots.cheap t p.B
    rw [time,Indexed.RecControl.Task.prep,Indexed.RecControl.Task.overhead,if_neg pos,if_neg ne,e]
    simp only [if_neg pos,if_neg ne,Indexed.RecControl.Parent.join,a,b]
    omega
  exact ((((stay.trans k₁).trans (k₂.sub le_rfl (by omega))).trans k₃).trans
    (k₄.sub le_rfl (by omega))).trans k₅

set_option maxHeartbeats 1800000 in
theorem execute (site : Sites Q pc worker) (hp : ¬Q.ReadsWidth) {V : Type} {key : V → ℕ}
    (t : Indexed.RecControl.Task V) (limit : t.k ≤ root) {j : ℕ} (hn : Keys.Names key q)
    (hv : t.d.vol ≤ q) (hk : t.k ≤ q) (hj : stride q ≤ j)
    (cap : j+t.fuel*stride q ≤ 42*(q*q)) :
    Computes q root Q pc worker j key t := by
  let _ := t.ty
  let _ := t.eq
  intro y s
  have h := task_spec t
  by_cases zero : t.fuel = 0
  · have br : branch t = .leaf none := by rw [branch,if_pos zero]
    rw [br] at h
    obtain ⟨z,run,out,m⟩ := exhausted site s zero
    obtain ⟨val,time⟩ := h
    refine ⟨z,_,ordinary hp run,?_,by rw [val]; exact out,by rw [m]; exact .refl _ _ _⟩
    rw [time,Indexed.RecControl.Task.overhead,if_pos zero]
    omega
  by_cases ne : t.d.vs.isEmpty = true
  · have br : branch t = .leaf (some Indexed.zero) := by rw [branch,if_neg zero,if_pos ne]
    rw [br] at h
    obtain ⟨z,run,out,m⟩ := vacuous site s zero t.hd hv ne
    obtain ⟨val,time⟩ := h
    refine ⟨z,_,ordinary hp run,?_,by rw [val]; exact out,by rw [m]; exact .refl _ _ _⟩
    rw [time,Indexed.RecControl.Task.overhead,if_neg zero,if_pos ne]
    omega
  have size : 2 ≤ q := by
    have nz : t.d.vs.length ≠ 0 :=
      fun h => ne (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp h))
    unfold Indexed.Data.vol at hv
    omega
  have lim : j+stride q ≤ 42*(q*q) :=
    le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero zero)) _) cap
  have room : Fits (width q) (42*(q*q)) :=
    (Pivot.room (by omega : 0 < q)).of_le (by unfold Pivot.base; omega)
  have hs : Space (width q) q j := ⟨by omega,hj,room.of_le lim⟩
  have fit : Fits (width q) t.fuel := room.of_le (by
    have : t.fuel ≤ t.fuel*stride q := Nat.le_mul_of_pos_right _ (by unfold stride; omega)
    omega)
  obtain ⟨z,_,start,time,keep,planned⟩ := planning site s hs fit (by omega) t.hd hn hv hk zero ne
  change Planned z q j t.fuel t.k key t.d t.split.val at planned
  change _ ≤ 32+240*t.split.time at time
  cases e : t.split.val with
  | none =>
    rw [e] at planned
    obtain ⟨v,run,out,m⟩ := failed site planned
    have br : branch t = .leaf none := by rw [branch,if_neg zero,if_neg ne,e]
    rw [br] at h
    obtain ⟨val,steps⟩ := h
    refine ⟨v,_,ordinary hp (start.trans run),?_,by rw [val]; exact out,by rw [m]; exact keep⟩
    rw [steps,Indexed.RecControl.Task.overhead,Indexed.RecControl.Task.prep,if_neg zero,if_neg ne,e]
    simp only [if_neg zero,if_neg ne]
    omega
  | some p =>
    rw [e] at planned
    have small := Indexed.Data.split_budget (k := t.k) t.hd e
    have hb : p.budget ≤ q := small.trans hk
    have c : Context q j t.fuel t.k key t.d p :=
      ⟨t.hd,hn,hv,hk,hb,hs,size,by omega,fit,lim⟩
    have next (X : Mask V) : j+stride q+(t.child X p.budget).fuel*stride q ≤ 42*(q*q) := by
      change _+(t.fuel-1)*stride q ≤ _
      rw [Nat.add_assoc,Nat.add_comm (stride q),← Nat.succ_mul,show (t.fuel-1).succ = t.fuel by omega]
      exact cap
    exact fork site hp t limit c ne e planned start time keep
      (execute site hp (t.child p.A p.budget) (small.trans limit) (Slots.subnames hn t p.A)
        ((t.child_vol _ _).trans hv) hb (Nat.le_add_left _ _) (next p.A))
      (execute site hp (t.child p.B p.budget) (small.trans limit) (Slots.subnames hn t p.B)
        ((t.child_vol _ _).trans hv) hb (Nat.le_add_left _ _) (next p.B))
termination_by t.fuel
decreasing_by all_goals change t.fuel-1 < t.fuel; omega

end DFVS.Flat.RecRAM
