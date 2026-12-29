import ShadeMark

/-! # The stored label is indexed by the length of the selected suffix -/
namespace DFVS.Flat.Shade
open Cslib.WordRAM
open Induce (Mem)
open Slots (WritesIn Words BankAt GraphAt width)
open Indexed (Mask)
open Indexed.Data (ranks ranks_count rankStep)
variable {a : Config} {w i x y z : ℕ} {M N : Mem}
  {V : Type} [DecidableEq V] {key : V → ℕ} {d : Indexed.Data V} {X : Mask V}

set_option maxHeartbeats 900000 in
theorem reverseScan (f : Fin a.s → ℕ) (L : List V) (hl : L.Nodup) (hk : Keys.Names key a.q)
    (lo : 8*a.q ≤ i) (hi : i+2*L.length ≤ a.stop) (hs : a.stop ≤ 10*a.q)
    (ha : a.label ≤ a.q) (hb : 24*a.q ≤ a.base) (hw : Fits w (a.base+a.q))
    (hd : Digits a M f) (hf : ∀ j, f j ≤ a.q) (hn : a.s ≤ a.q)
    (hr : Block.HoldsList i (Induce.words key (Induce.diag L)) M)
    (hv : ∀ v, M (key v) = (X v).toNat) :
    ∃ N x y z t, t ≤ 16*L.length ∧
      Run w a 0 ⟨M,i+2*L.length,0,0,0,0⟩ 0 ⟨N,i,(L.filter X).length,x,y,z⟩ t ∧
      WritesIn M N a.base (a.base+a.q) ∧
      ∀ v ∈ L, N (key v+a.base) = value a f ((ranks (L.filter X)).2 v) (X v) := by
  induction L generalizing i with
  | nil => exact ⟨M,0,0,0,0,le_rfl,.refl _,fun _ _ => rfl,by simp⟩
  | cons u L ih =>
    obtain ⟨hu,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨first,_,tail⟩ :=
      (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    rw [List.length_cons,Nat.mul_succ] at hi ⊢
    obtain ⟨P,x,y,z,t,le,go,fr,out⟩ := ih (i:=i+2) hl (by omega) (by omega) tail
    have hit := hk.lt u
    have hp : Digits a P f := by
      intro j
      exact (fr _ (.inl (by have := j.isLt; omega))).trans (hd j)
    let k := (L.filter X).length
    have lt : k < a.q := by unfold k; have := List.length_filter_le X L; omega
    obtain ⟨r,le',step⟩ := mark (x:=x) (y:=y) (z:=z) (i:=i) f (X u) lo lt hit ha
      (hw.of_le (by omega)) hw hp hf ((fr i (.inl (by omega))).trans first)
      ((fr _ (.inl (by omega))).trans (hv u))
    have len : ((u::L).filter X).length = k+(X u).toNat := by
      cases e : X u <;> simp [e,k]
    rw [show i+2*(L.length+1) = i+2+2*L.length by omega,len]
    refine ⟨_,_,_,_,_,?_,go.trans step,?_,?_⟩
    · omega
    · exact fr.trans (fun n e => Function.update_of_ne (by omega) _ _)
    intro v h
    rcases List.mem_cons.mp h with rfl|hv
    · rw [Function.update_self]
      cases e : X v
      · simp [value]
      · rw [List.filter_cons_of_pos e,show k = (ranks (L.filter X)).1 from (ranks_count _).symm]; simp [ranks,rankStep]
    · have ne : v ≠ u := fun e => hu (e ▸ hv)
      rw [Function.update_of_ne (fun e => ne (hk.inj (Nat.add_right_cancel e))),out v hv]
      cases e : X u <;> simp [e,ranks,rankStep,Function.update_of_ne ne]

end DFVS.Flat.Shade
