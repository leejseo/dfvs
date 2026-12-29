import ResidentISASolve
import WalkRun

/-! # Exact writes and calls for the mutable mask gates -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open RegionStage (Stage base)
open Link (Arg Layout Segment)
open Slots (width Words GraphAt WritesIn BankAt)
open Gates (Gate)
open Indexed (Mask)
open LinkBanks (Loc)
open LinkGate (Addr low high)
open Induce (Mem)
variable {V : Type} [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ}
  {M N : Mem} {q a b c k j : ℕ} {X Y Z : Mask V} {g : Gate} {y : Data 48}

structure Applied (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (M N : Mem)
    (g : Gate) (a b c : ℕ) (X Y Z : Mask V) : Prop
    extends Stage q key d M N c (SccReset.cost d+Gates.cost g d) Z where
  calls : ∃ T, SccReset.Cleared (width q) q (c-6*q) M T key d ∧
    Gates.Applied (width q) q T N key d g a b c X Y

theorem apply (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (g : Gate)
    (hx : BankAt M key X a) (hy : BankAt M key Y b)
    (ha : a+q ≤ c) (hb : b+q ≤ c) (lo : base q ≤ c) (hi : c+q ≤ base q+13*q)
    (val : Gates.value g d X Y = Z) :
    ∃ N, Applied q key d M N g a b c X Y Z := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have big := RegionStage.lower hq
  let j := c-6*q
  have hj : j+6*q = c := by unfold j; omega
  have fit : Fits (width q) (j+7*q) := (Pivot.room hq).of_le (by unfold base at hi; omega)
  obtain ⟨T,r⟩ := SccReset.execute hd hn hv hm fit (by omega) hg
  have fr : WritesIn M T c (c+q) := r.frame.widen (by omega) (by omega)
  have ht : GraphAt T key d (8*q) := Block.HoldsList.frame hg (fun _ _ h => fr _ (.inl (by
    have := Slots.length_le key d; omega)))
  have hz : BankAt T key Indexed.zero (j+6*q) := by
    intro v
    rw [Nat.add_comm]
    exact r.zero v
  obtain ⟨N,go⟩ := Gates.execute g hn hv r.words ht (fit.of_le (by omega)) (by omega)
    (by omega) (by omega) (hx.frame hn.lt (fr.keep (.inl ha)))
    (hy.frame hn.lt (fr.keep (.inl hb))) hz
  have f : WritesIn M N c (c+q) := fr.trans (go.frame.widen (by omega) (by omega))
  refine ⟨N,⟨go.words,Block.HoldsList.frame hg (fun _ _ h => f _ (.inl ?_)),
    f.keep (.inl ?_),.gate r go,?_,f⟩,T,r,?_⟩
  · have := Slots.length_le key d; omega
  · unfold base Pivot.base at lo; omega
  · rw [← hj,← val]; exact go.output

  · rw [hj] at go; exact go

theorem gate_run (h : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (s t u : Addr) (hs : s.atQ q+q ≤ u.atQ q) (ht : t.atQ q+q ≤ u.atQ q)
    (lo : 20*q ≤ u.atQ q) (hi : u.atQ q+q ≤ base q+13*q)
    (e : Applied q key d y.mem N g (s.atQ q) (t.atQ q) (u.atQ q) X Y Z) :
    ∃ z, (LinkGate.compute g s t u).RunsTo (width q) y z (LinkGate.cost d g) ∧
      Loc z d q k j ∧ z.mem = N := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  unfold base at hi
  obtain ⟨go,ad,fr⟩ := LinkGate.setup h hq s t u hs ht (by omega)
  have h' := h.frame (r := 0) (by decide) (fun i hi _ => fr i hi)
  obtain ⟨T,f,gg⟩ := e.calls
  have fit := (Pivot.room hq).of_le (show u.atQ q+q ≤ _ by omega)
  obtain ⟨x,move,t,rfl,fr'⟩ := LinkGate.wipe h' ad hv hm lo fit f
  have hx := h'.frame (r := 0) (by decide) (fun i hi _ => fr' i hi)
  obtain ⟨z,use,eq,fr''⟩ := LinkGate.operate hx t hq gg
  have u := (go.seq move).seq use
  rw [show 10 + (9 + 2 * SccReset.cost d) + (15 + 2 * Gates.cost g d) =
    LinkGate.cost d g by unfold LinkGate.cost; omega] at u
  exact ⟨z,u,hx.frame (r := 0) (by decide) (fun i hi _ => fr'' i hi),eq⟩


def clear := (Segment.assignments (LinkGate.args (low 0) (low 0) (low 20))).seq LinkGate.clear

theorem clear_good : clear.Good :=
  (Segment.assignments_good _).seq (Link.call_good _ _ SccReset.fixed.2 _ _)

omit [DecidableEq V] in
theorem clear_run (h : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (e : SccReset.Cleared (width q) q (14*q) y.mem N key d) :
    ∃ z, clear.RunsTo (width q) y z (10+(9+2*SccReset.cost d)) ∧
      Loc z d q k j ∧ z.mem = N := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  obtain ⟨go,ad,fr⟩ := LinkGate.setup h hq (low 0) (low 0) (low 20)
    (by simp [low,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega)
  simp only [Addr.atQ,low,Bool.false_eq_true,if_false,Nat.zero_mul,Nat.zero_add] at ad
  have h' := h.frame (r := 0) (by decide) (fun i hi _ => fr i hi)
  have fit := (WalkState.room hq).of_le (show 20*q + q ≤ _ by omega)
  rw [show 14*q = 20*q-6*q by omega] at e
  obtain ⟨x,move,_,eq,fr'⟩ := LinkGate.wipe h' ad hv hm le_rfl fit e
  exact ⟨x,go.seq move,h'.frame (r := 0) (by decide) (fun i hi _ => fr' i hi),eq⟩

end DFVS.Flat.WalkISA
