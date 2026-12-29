import ThinStep

/-! # Iterating the size selector without an external mask -/
namespace DFVS.Flat.ThinCounter
open Induce (Mem)
open Indexed (Code Mask zero read)
open Slots (Words GraphAt BankAt width)
open GateMachine (Preserved)
variable {V : Type} [DecidableEq V] [Fintype V] {M N : Mem} {d : Indexed.Data V}
  {key : V → ℕ} {q src s j h : ℕ} {T : Mask V}

theorem subset (hd : d.Valid) (T : Mask V) (s j : ℕ) :
    read (d.select T (d.hasSize s) j).val ⊆ read T := by
  let f := choose d s
  have incl (L : List (Mask V)) (h : ∀ x ∈ L, read x ⊆ read T) (z : ℕ × Mask V)
      (hz : read z.2 ⊆ read T) :
      read (L.foldl (fun a x => (f a x).val) z).2 ⊆ read T := by
    induction L generalizing z with
    | nil => exact hz
    | cons x xs ih =>
      rw [List.foldl_cons]
      apply ih (fun a e => h a (.tail _ e))
      simp only [f,choose,Code.val_bind,Code.val_pure]
      split
      · simp only [Indexed.Data.chooseStep]
        split
        · exact h x (.head _)
        · exact hz
      · exact hz
  change read ((do
    let r ← d.subsets T f (j+1,zero)
    pure r.2 : Code (Mask V))).val ⊆ _
  rw [Code.val_bind,Code.val_pure,hd.subsets]
  exact incl _ (fun x e => (hd.mem_seq _ _).mp e) _ (by simp [Indexed.read_zero])

structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (T : Mask V)
    (src h s j : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  frame : Preserved q M N
  result : BankAt N key (d.thin T h s j).val (7*q)
  small : (d.card (d.thin T h s j).val).val ≤ h
  trace : ∃ P, Loaded q src M P key d T ∧ Counted q P N key d T s j

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (ht : BankAt M key T src)
    (lo : q ≤ src) (hi : src+q ≤ 20*q) (hb : (d.card T).val ≤ h) (hs : s ≤ 2*q) (j : ℕ) :
    ∃ N, Computed q M N key d T src h s j := by
  obtain ⟨P,p⟩ := load hd hn hv hm hg ht lo hi
  obtain ⟨N,r⟩ := counted hd hn hv hs j p
  refine ⟨N,r.words,r.graph,p.frame.trans r.frame,?_,?_,P,p,r⟩
  · simpa only [Indexed.Data.thin,Code.val_bind,if_pos hb] using r.result
  · simp only [Indexed.Data.thin,Code.val_bind,if_pos hb]
    rw [hd.card] at hb ⊢
    exact (Finset.card_le_card (subset hd T s j)).trans hb

end DFVS.Flat.ThinCounter
