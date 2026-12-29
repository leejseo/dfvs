import BackFrame

/-! # A bound on the ticket parameters without an acyclicity hypothesis -/
namespace DFVS.Flat.Back
open Indexed (Mask oracleFree read cup single diff read_cup)
open Finset
open Indexed.Data
open private saved_spec joinGuess from DFVS.RamRestoreGuess
open RamTicket
variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
    {q h i j t : ℕ} {key : V → ℕ} {v : V} {X Y W I : Mask V}
    {M N : Induce.Mem} {F : Restoration.Frames V}

theorem checked (hd : d.Valid) (ok : (d.disjoint W j).val = some X) :
    (Indexed.read X).card ≤ j := by
  simp only [disjoint,Indexed.Code.val_bind] at ok
  rw [hd.card W,program_val] at ok
  exact ((hd.fold_spec W (schedule (Indexed.read W).card j) none (by simp)).1 _ ok).1

theorem guess (hd : d.Valid) (hx : (d.tryGuess oracleFree W j I).val = some X) :
    (Indexed.read X).card ≤ j := by
  simp only [tryGuess,Indexed.Code.val_bind,hd.card,hd.subset] at hx
  split at hx
  · rename_i hi
    simp only [Indexed.Code.val_bind,hd.card,hd.materialize] at hx
    split at hx
    · change some I = some X at hx
      cases hx
      exact hi.2
    simp only [Indexed.Code.val_bind] at hx
    cases hz : (oracleFree (d.isolate I).val (diff W I) (j-(Indexed.read I).card)).val with
    | none => rw [hz,joinGuess,Indexed.Code.val_pure] at hx; contradiction
    | some Y =>
      have hy := checked (hd.isolate I) hz
      simp only [hz,joinGuess,Indexed.Code.val_bind,Indexed.Code.val_pure,hd.materialize,
        Option.some.injEq] at hx
      subst X
      rw [read_cup]
      exact (card_union_le _ _).trans (by omega)
  rw [Indexed.Code.val_pure] at hx
  contradiction

theorem insert_limit (hd : d.Valid) (hx : (Restoration.insert d X v j).1 = some Y) :
    (Indexed.read Y).card ≤ j := by
  rw [(Restoration.insert_eq d X v j).1] at hx
  simp only [restoreOne,Indexed.Code.val_bind,hd.materialize,hd.card] at hx
  split at hx
  · rename_i he
    simp only [Indexed.Code.val_pure,Option.some.injEq] at hx
    subst Y
    exact he
  simp only [compressKnown,hd.subsets] at hx
  obtain ⟨_,_,ok⟩ := (saved_spec d oracleFree (cup (single v) X) j (d.seq (cup (single v) X))).1 _ hx
  exact guess hd ok

theorem ascent_limit (a : Restoration.Ascent q key j i F M N t)
    (hx : (Restoration.unwind j F).1 = some X) : (Indexed.read X).card ≤ j := by
  cases a with
  | nil =>
    change some Indexed.zero = some X at hx
    cases hx
    simp
  | skip _ fail => simp [Restoration.unwind,fail] at hx
  | @use _ _ _ _ _ _ F g v Y _ ok ap =>
    refine insert_limit (v:=v) (X:=Y) (j:=j) ap.site.valid ?_
    simpa [Restoration.unwind,ok] using hx

end DFVS.Flat.Back
