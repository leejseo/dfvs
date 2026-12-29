import RegionStage

/-! Exact locations of the two physical boundary-building calls. -/
namespace DFVS.Flat.ExactBoundary
open RegionStage (Stage)
open Pivot (base)
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words GraphAt Keep width stride BankAt WritesIn)
open Indexed (Mask)
open Gates (Gate)
variable {V : Type} [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ}
  {M N : Mem} {q i a b c t : ℕ} {X Y Z : Mask V}


structure Done (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (M N : Mem) (X : Mask V) : Prop
    extends Stage q key d M N (base q) (SccReset.cost d+Gates.cost .boundary d)
      (d.boundary X).val where
  calls : ∃ T, SccReset.Cleared (width q) q (base q-6*q) M T key d ∧
    Gates.Applied (width q) q T N key d .boundary 0 0 (base q) X X

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (hx : BankAt M key X 0) : ∃ N, Done q key d M N X := by
  let c := base q
  have lo : base q ≤ c := le_rfl
  have hi : c+q ≤ base q+13*q := by unfold c; omega
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have big := RegionStage.lower hq
  unfold RegionStage.base at big
  have ha : 0+q ≤ c := by unfold c; omega
  let j := c-6*q
  have hj : j+6*q = c := by unfold j; omega
  have fit : Fits (width q) (j+7*q) := (Pivot.room hq).of_le (by omega)
  obtain ⟨T,r⟩ := SccReset.execute hd hn hv hm fit (by omega) hg
  have fr : WritesIn M T c (c+q) := r.frame.widen (by omega) (by omega)
  have ht : GraphAt T key d (8*q) := Block.HoldsList.frame hg (fun _ _ h => fr _ (.inl (by
    have := Slots.length_le key d; omega)))
  have hz : BankAt T key Indexed.zero (j+6*q) := by
    intro v
    rw [Nat.add_comm]
    exact r.zero v
  obtain ⟨N,go⟩ := Gates.execute .boundary hn hv r.words ht (fit.of_le (by omega)) (by omega)
    (by omega) (by omega) (hx.frame hn.lt (fr.keep (.inl ha)))
    (hx.frame hn.lt (fr.keep (.inl ha))) hz
  have f : WritesIn M N c (c+q) := fr.trans (go.frame.widen (by omega) (by omega))
  refine ⟨N,⟨go.words,Block.HoldsList.frame hg (fun _ _ h => f _ (.inl ?_)),
    f.keep (.inl ?_),.gate r go,?_,f⟩,T,r,?_⟩
  · have := Slots.length_le key d; omega
  · unfold base at lo; omega
  · have eq := go.output
    rw [hj,Gates.boundary hd X] at eq; exact eq
  · rw [hj] at go; exact go

end DFVS.Flat.ExactBoundary
