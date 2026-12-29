import GuessInput
import Interleave
import GuessWork

/-! # Intersection guesses during restoration

The RAM program exposes one mask at a time. The value kept by the
accumulator at 5q is the first successful reply on these visits.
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
  | none, I => GuessWork.charge d W j I
  | some _, _ => 1

def bill (d : Indexed.Data V) (W : Mask V) (j : ℕ) :
    Option (Mask V) → List (Mask V) → ℕ
  | _, [] => 0
  | a, I :: xs =>
    fee d W j a I + bill d W j (d.saveFirst oracleFree W j a I).val xs

theorem bill_le (hd : d.Valid) (W : Mask V) (j : ℕ) (a : Option (Mask V)) (xs : List (Mask V)) :
    bill d W j a xs ≤ 33*SubsetLoop.body (d.saveFirst oracleFree W j) a xs := by
  induction xs generalizing a with
  | nil => simp [bill,SubsetLoop.body]
  | cons I xs ih =>
    rw [bill,SubsetLoop.body,Nat.mul_add]
    refine Nat.add_le_add ?_ (ih _)
    cases a with
    | none => exact GuessWork.charge_le hd W I j
    | some _ => exact show 1 ≤ 33*1 by decide

def charge (d : Indexed.Data V) (W : Mask V) (j z : ℕ) : ℕ :=
  if z = 1 then 1 else
    Reinsert.listTime d W + (SubsetLoop.cost (d.vs.filter W).length +
      bill d W j none (d.seq W))

def first (d : Indexed.Data V) (W : Mask V) (j : ℕ) :=
  (d.seq W).foldl (fun a x => (d.saveFirst oracleFree W j a x).val) none

theorem first_eq (hd : d.Valid) (W : Mask V) (j : ℕ) :
    first d W j = (d.compressKnown oracleFree W j).val :=
  (SubsetLoop.accumulate hd W (d.saveFirst oracleFree W j) none).1

omit [Fintype V] in
theorem enum_le {A : Type} (hd : d.Valid) (f : A → Mask V → Indexed.Code A) (a : A)
    (L : List V) (x : Mask V) :
    SubsetLoop.cost L.length + 33*SubsetLoop.body f a (Indexed.Data.order L x) +
      3*(Indexed.Data.order L x).length ≤ 40*(d.enumSub f L x a).time := by
  induction L generalizing x a with
  | nil =>
    have := SubsetLoop.body_pos f a [x]
    simp only [Indexed.Data.order,SubsetLoop.body,SubsetLoop.cost,SubsetLoop.time,
      Indexed.Data.enumSub,List.length_nil,List.length_cons] at *
    omega
  | cons v vs ih =>
    have := ih a x
    have := ih ((Indexed.Data.order vs x).foldl (fun z y => (f z y).val) a)
      (Indexed.cup (Indexed.single v) x)
    simp only [Indexed.Data.order,List.length_cons,List.length_append,SubsetLoop.cost,
      SubsetLoop.time,SubsetLoop.body_append,Indexed.Data.enumSub,Indexed.Code.time_bind,
      hd.materialize,hd.enumSub] at *
    omega

theorem charge_le (hd : d.Valid) (W : Mask V) (j z : ℕ) :
    charge d W j z ≤ 40*(Reinsert.resume oracleFree d W j z).time := by
  rw [charge,Reinsert.resume]
  split
  · simp
  · have ha := enum_le hd (d.saveFirst oracleFree W j) none (d.vs.filter W) Indexed.zero
    have hl := List.length_filter_le W d.vs
    have hf := bill_le hd W j none (d.seq W)
    have hb := SubsetLoop.body_le hd (d.saveFirst oracleFree W j) none (d.vs.filter W) Indexed.zero
    simp only [Indexed.Data.compressKnown,Indexed.Data.seq,Indexed.Data.subsets,
      Indexed.Code.time_bind,Indexed.Data.val_list,Indexed.Data.time_list,Reinsert.listTime] at ha hf ⊢
    omega

/-- The accumulator at 5q suppresses all further tests after the first success. -/
def Call (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) (g j : ℕ)
    (M N : Mem) (a : Option (Mask V)) (x : Mask V) : Prop :=
  match a with
  | none => GuessWork.Tested q M N key d W g j x
  | some _ => N = M

/-- The next accumulator value comes from the physical return flag,
the count in the scan registers and the residual bank. -/
theorem Call.test {I : Mask V} (hc : Call q key d W g j M N none I) :
    ∃ T i t answer count,
      run (width q) GuessGuard.program (GuessGuard.ram d)
        ⟨0,(GuessGuard.entry M d q g j).data⟩ = some (answer,t) ∧
      count = (Indexed.read I).card ∧
      GuessWork.Return q i T N key d W j I ∧
      Slots.Reply N key (d.saveFirst oracleFree W j none I).val (5*q) ∧
      (d.saveFirst oracleFree W j none I).val =
        (GuessGuard.resume d I (GuessGuard.stored T q key) j count answer).val ∧
      t + GuessWork.after d W j I ≤ fee d W j none I := by
  change GuessWork.Tested q M N key d W g j I at hc
  obtain ⟨T,i,p,_,a⟩ := hc.trace
  obtain ⟨t,ht,h⟩ := p.halt
  refine ⟨T,i,t,_,_,h,rfl,a,hc.result,?_,Nat.add_le_add_right ht _⟩
  rw [p.stored_eq,← hc.valid.card]
  exact (GuessGuard.agreement d W j I hc.valid).1

theorem keeps {a b : Option (Mask V)} {s u : State 7} {xs : List (Mask V)} {l : ℕ}
    (hn : Keys.Names key q)
    (r : Interleave.Trace q key (d.saveFirst oracleFree W j) (Call q key d W g j) s u a b xs l)
    (h : Slots.Reply s.data.mem key a (5*q)) : Slots.Reply u.data.mem key b (5*q) := by
  induction r with
  | @visit M N e i c x a y read call reset =>
    cases y with
    | none => exact (show GuessWork.Tested q M N key d W g j a from call).result
    | some X =>
      change N = M at call
      subst N
      exact h
  | @raise M _ _ _ _ v a hu _ | @lower M _ _ _ _ v a hu _ =>
    exact h.frame hn.lt (fun z lo _ => Function.update_of_ne (by omega) _ _)
  | seq _ _ left right => exact right (left h)

structure Safe (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W : Mask V) (g : ℕ)
    (M : Mem) : Prop where
  source : ∃ i, WorkTransfer.Source q i M key d
  bank : BankAt M key W g
  words : Words (width q) M

omit [DecidableEq V] [Fintype V] in
theorem Safe.frame (hs : Safe q key d W g M) (hn : Keys.Names key q)
    (hi : g+q ≤ 3*q) (h : WritesIn M N (5*q) (6*q)) (hw : Words (width q) N) :
    Safe q key d W g N :=
  ⟨hs.source.imp (fun _ a => a.frame (fun z l => h z (.inr (by omega)))),
    hs.bank.frame hn.lt (h.keep (.inl (by omega))),hw⟩

omit [DecidableEq V] [Fintype V] in
theorem Safe.change (hs : Safe q key d W g M) (hn : Keys.Names key q)
    (lo : q ≤ g) (ho : Fits (width q) 1) {u b : ℕ}
    (hu : u < q) (hb : b = 0 ∨ b = 1) : Safe q key d W g (Function.update M u b) := by
  refine ⟨hs.source.imp (fun _ a => a.frame (fun _ l => Function.update_of_ne (by omega) _ _)),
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

theorem execute {i : ℕ} (hd : d.Valid) (hv : d.vol ≤ q) (hn : Keys.Names key q)
    (hm : Words (width q) M) (hg : WorkTransfer.Source q i M key d)
    (hz : BankAt M key Indexed.zero 0) (hw : BankAt M key W g)
    (lo : q ≤ g) (hi : g+q ≤ 3*q) (hj : j ≤ q) (z : ℕ) :
    ∃ N, Resume q key d W g j z M N ∧ WritesIn M N (4*q) (6*q) ∧
      Words (width q) N ∧ BankAt N key W g := by
  by_cases h : z = 1
  · exact ⟨M,by rw [Resume,if_pos h],fun _ _ => rfl,hm,hw⟩
  obtain ⟨T,a⟩ := GuessInput.from_diagonal hd hv hn hm hg.diagonal hz hw lo hi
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
      obtain ⟨i,hg⟩ := sp.source
      obtain ⟨R,c⟩ := GuessWork.execute hd hn hv sp.words hg hx sp.bank lo hi hj
      exact ⟨R,c,sp.frame hn hi c.frame c.words,c.frame⟩
  obtain ⟨N,go,sn,fr⟩ := Interleave.execute (f := d.saveFirst oracleFree W j)
    (Safe q key d W g) (fun _ _ _ v => v.change hn lo ho) call a.nodup hn hq hl a.fits
    a.held a.zero ⟨⟨i,hg.frame (fun z l => a.frame z (.inr (by omega)))⟩,a.input,a.words⟩ none
  refine ⟨N,?_,(a.frame.widen le_rfl (by omega)).trans (fr.widen (by omega) le_rfl),
    sn.words,sn.bank⟩
  rw [Resume,if_neg h]
  exact ⟨T,a,he,go,by rw [Reinsert.resume,if_neg h]; exact first_eq hd _ _⟩

theorem Resume.output (h : Resume q key d W g j z M N) (hn : Keys.Names key q) (hz : z ≠ 1) :
    Slots.Reply N key (Reinsert.resume oracleFree d W j z).val (5*q) := by
  rw [Resume,if_neg hz] at h
  obtain ⟨T,_,_,go,e⟩ := h
  obtain ⟨_,_,trace,_⟩ := go.trace
  rw [← e]
  exact keeps hn trace (by intro _ he; cases he)

end DFVS.Flat.Guesses
