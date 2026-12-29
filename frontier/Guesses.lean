import GuessInput
import Interleave
import GuessGuard

/-! # Intersection guesses during restoration

The RAM program exposes one mask at a time. The value kept by the
indexed accumulator is the first successful reply on these visits.
-/
namespace DFVS.Flat.Guesses
open Cslib.WordRAM
open Indexed (Mask oracleFree)
open Slots (BankAt WritesIn Words width)
open Induce (Mem)
open SubsetLoop (Enumeration)
variable {V : Type} [DecidableEq V] [Fintype V] {d : Indexed.Data V} {W : Mask V}
  {key : V → ℕ} {q g j z : ℕ} {M N : Mem}

def fee (d : Indexed.Data V) (W : Mask V) (j : ℕ) :
    Option (Mask V) → Mask V → ℕ
  | none, I => GuessGuard.charge d W j I
  | some _, _ => 1

def bill (d : Indexed.Data V) (W : Mask V) (j : ℕ) :
    Option (Mask V) → List (Mask V) → ℕ
  | _, [] => 0
  | a, I :: xs =>
    fee d W j a I + bill d W j (d.saveFirst oracleFree W j a I).val xs

theorem bill_le (hd : d.Valid) (W : Mask V) (j : ℕ) (a : Option (Mask V)) (xs : List (Mask V)) :
    bill d W j a xs ≤ 4*SubsetLoop.body (d.saveFirst oracleFree W j) a xs := by
  induction xs generalizing a with
  | nil => simp [bill,SubsetLoop.body]
  | cons I xs ih =>
    rw [bill,SubsetLoop.body,Nat.mul_add]
    refine Nat.add_le_add ?_ (ih _)
    cases a with
    | none => exact GuessGuard.charge_le d W j I hd
    | some _ => exact show 1 ≤ 4*1 by decide

def charge (d : Indexed.Data V) (W : Mask V) (j z : ℕ) : ℕ :=
  if z = 1 then 1 else
    Reinsert.listTime d W + (SubsetLoop.cost (d.vs.filter W).length +
      bill d W j none (d.seq W))

def first (d : Indexed.Data V) (W : Mask V) (j : ℕ) :=
  (d.seq W).foldl (fun a x => (d.saveFirst oracleFree W j a x).val) none

theorem first_eq (hd : d.Valid) (W : Mask V) (j : ℕ) :
    first d W j = (d.compressKnown oracleFree W j).val :=
  (SubsetLoop.accumulate hd W (d.saveFirst oracleFree W j) none).1

theorem charge_le (hd : d.Valid) (W : Mask V) (j z : ℕ) :
    charge d W j z ≤ 40*(Reinsert.resume oracleFree d W j z).time := by
  rw [charge,Reinsert.resume]
  split
  · simp
  · have ha := (SubsetLoop.accumulate hd W (d.saveFirst oracleFree W j) none).2
    have he : Reinsert.listTime d W ≤ 20*(d.compressKnown oracleFree W j).time := by
      have h := List.length_filter_le W d.vs
      simp only [Reinsert.listTime,Indexed.Data.compressKnown,Indexed.Data.subsets,
        Indexed.Code.time_bind,Indexed.Data.val_list,Indexed.Data.time_list]
      omega
    have hf := bill_le hd W j none (d.seq W)
    have hb := SubsetLoop.body_le hd (d.saveFirst oracleFree W j) none (d.vs.filter W) Indexed.zero
    simp only [Indexed.Data.compressKnown,Indexed.Data.seq,Indexed.Data.subsets,
      Indexed.Code.time_bind,Indexed.Data.val_list] at ha he hf ⊢
    omega

/-- The indexed accumulator suppresses all further tests after the first success. -/
def Call (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) (g j : ℕ)
    (M N : Mem) (a : Option (Mask V)) (x : Mask V) : Prop :=
  match a with
  | none => d.Valid ∧ GuessGuard.Prepared q M N key d W g j x
  | some _ => N = M

/-- The next accumulator value comes from the physical return flag,
the count in the scan registers and the residual bank. -/
theorem Call.test {I : Mask V} (hc : Call q key d W g j M N none I) :
    ∃ t answer count,
      run (width q) GuessGuard.program (GuessGuard.ram d)
        ⟨0,(GuessGuard.entry M d q g j).data⟩ = some (answer,t) ∧
      count = (Indexed.read I).card ∧
      let a := GuessGuard.resume d I (GuessGuard.stored N q key) j count answer
      (d.saveFirst oracleFree W j none I).val = a.val ∧ t + a.time ≤ fee d W j none I := by
  change d.Valid ∧ GuessGuard.Prepared q M N key d W g j I at hc
  obtain ⟨t,y,x,r,_,_,c,_,_,val,le,_⟩ := hc.2.tryGuess hc.1
  exact ⟨t,y,x.count,r,c,val,le⟩

structure Safe (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) (g : ℕ)
    (M : Mem) : Prop where
  diagonal : Block.HoldsList (8*q) (Induce.vertices key d) M
  bank : BankAt M key W g
  words : Words (width q) M

omit [DecidableEq V] [Fintype V] in
theorem Safe.frame (hs : Safe q key d W g M) (hn : Keys.Names key q)
    (hi : g+q ≤ 3*q) (h : WritesIn M N (5*q) (6*q)) (hw : Words (width q) N) :
    Safe q key d W g N :=
  ⟨hs.diagonal.frame (fun z l _ => h z (.inr (by omega))),
    hs.bank.frame hn.lt (h.keep (.inl (by omega))),hw⟩

omit [DecidableEq V] [Fintype V] in
theorem Safe.change (hs : Safe q key d W g M) (hn : Keys.Names key q)
    (lo : q ≤ g) (ho : Fits (width q) 1) {u b : ℕ}
    (hu : u < q) (hb : b = 0 ∨ b = 1) : Safe q key d W g (Function.update M u b) := by
  refine ⟨hs.diagonal.frame (fun _ l _ => Function.update_of_ne (by omega) _ _),
    hs.bank.frame hn.lt (fun _ l _ => Function.update_of_ne (by omega) _ _),?_⟩
  intro z
  by_cases h : z = u
  · subst z
    rw [Function.update_self]
    exact ho.of_le (by omega)
  · rw [Function.update_of_ne h]
    exact hs.words z

def Resume (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V)
    (g j z : ℕ) (M N : Mem) : Prop :=
  if z = 1 then N = M else
    ∃ T, GuessInput.Ready q key d W g M T ∧
    Enumeration (width q) (4*q) T key (d.vs.filter W) ∧
    Interleave.Complete q key (d.saveFirst oracleFree W j) (Call q key d W g j)
      T N (d.vs.filter W) none ∧
    first d W j = (Reinsert.resume oracleFree d W j z).val

theorem execute (hd : d.Valid) (hv : d.vol ≤ q) (hn : Keys.Names key q)
    (hm : Words (width q) M) (hg : Block.HoldsList (8*q) (Induce.vertices key d) M)
    (hz : BankAt M key Indexed.zero 0) (hw : BankAt M key W g)
    (lo : q ≤ g) (hi : g+q ≤ 3*q) (hj : j ≤ q) (z : ℕ) :
    ∃ N, Resume q key d W g j z M N ∧ WritesIn M N (4*q) (6*q) ∧
      Words (width q) N ∧ BankAt N key W g := by
  by_cases h : z = 1
  · exact ⟨M,by rw [Resume,if_pos h],fun _ _ => rfl,hm,hw⟩
  obtain ⟨T,a⟩ := GuessInput.from_diagonal hd hv hn hm hg hz hw lo hi
  have he := SubsetLoop.enumerate (fun v => by have := hn.lt v; omega) hn.inj
    a.fits a.held a.zero a.nodup
  have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos _) hv
  have ho : Fits (width q) 1 := a.fits.of_le (by omega)
  have hl : (d.vs.filter W).length ≤ q :=
    (List.length_filter_le _ _).trans (by unfold Indexed.Data.vol at hv; omega)
  have call : ∀ b P x, Safe q key d W g P → BankAt P key x 0 →
      ∃ R, Call q key d W g j P R b x ∧ Safe q key d W g R ∧ WritesIn P R (5*q) (6*q) := by
    intro b P x sp hx
    cases b with
    | some _ => exact ⟨P,rfl,sp,fun _ _ => rfl⟩
    | none =>
      obtain ⟨R,c⟩ := GuessGuard.prepare hd hn hv sp.words lo hi hj sp.diagonal hx sp.bank
      exact ⟨R,⟨hd,c⟩,sp.frame hn hi (c.frame hn) c.fits,c.frame hn⟩
  obtain ⟨N,go,sn,fr⟩ := Interleave.execute (f := d.saveFirst oracleFree W j)
    (Safe q key d W g) (fun _ _ _ v => v.change hn lo ho) call a.nodup hn hq hl a.fits
    a.held a.zero ⟨a.diagonal,a.input,a.words⟩ none
  refine ⟨N,?_,(a.frame.widen le_rfl (by omega)).trans (fr.widen (by omega) le_rfl),
    sn.words,sn.bank⟩
  rw [Resume,if_neg h]
  exact ⟨T,a,he,go,by rw [Reinsert.resume,if_neg h]; exact first_eq hd _ _⟩

end DFVS.Flat.Guesses
