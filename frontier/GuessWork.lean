import LinkTransfer
import TicketTotal
import GuessUnion

/-! # A checked ticket reply in the restoration bank -/
namespace DFVS.Flat.GuessWork
open Cslib.WordRAM
open WorkMemory (pair)
open Induce (Mem)
open Slots (Words BankAt WritesIn Reply width)
open Indexed (Mask diff cup oracleFree Code)
open GuessGuard (status)
variable {V : Type} [DecidableEq V] [Fintype V] {M A B N : Mem}
  {key : V → ℕ} {d : Indexed.Data V} {W I R : Mask V} {q i j g : ℕ}

/-- A failed call has no payload. A successful one replaces the residual bank. -/
def save (q : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V) : Option (Mask V) → Mem
  | none => M
  | some X => Slots.put M (5*q) q key d X

def deliver (q : ℕ) (T : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W : Mask V) (j : ℕ) (I : Mask V) :=
  save q T key d (d.tryGuess oracleFree W j I).val

def after (d : Indexed.Data V) (W : Mask V) (j : ℕ) (I : Mask V) :=
  GuessGuard.ram d +
    if status d W j I = 0 then 19 else
    if status d W j I = 1 then 2*GuessUnion.cost d + 33 else
      2*(LinkTransfer.time d I + GuessUnion.cost d) + 67 +
        TicketMachine.charge (d.isolate I).val (diff W I) (j-(d.card I).val)

def charge (d : Indexed.Data V) (W : Mask V) (j : ℕ) (I : Mask V) :=
  GuessGuard.ram d + after d W j I

theorem charge_le (hd : d.Valid) (W I : Mask V) (j : ℕ) :
    charge d W j I ≤ 33*(d.tryGuess oracleFree W j I).time := by
  have := GuessIsolate.size_le d I
  have := TicketMachine.charge_le (hd.isolate I) (diff W I) (j-(d.card I).val)
  rw [(GuessGuard.agreement d W j I hd).2]
  simp only [charge,GuessGuard.ram,after,GuessGuard.residual,GuessGuard.resume,
    oracleFree,
    GuessUnion.cost,LinkTransfer.time]
  split
  · simp; omega
  · split <;> simp only [Code.time_bind,Code.time_pure,Indexed.Data.time_isolate] <;> omega

def Merge (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (I : Mask V) :
    Option (Mask V) → Prop
  | none => N = M
  | some Y => GuessUnion.Written (width q+1) q (2^width q) (5*q) M N key d I Y

omit [Fintype V] in
theorem merge (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (ha : Words (width q) A)
    (hg : WorkTransfer.Source q i M key d)
    (hx : BankAt M key I 0) (x : Option (Mask V)) (hy : Reply A key x 0) :
    Merge q (pair (width q) M A)
      (pair (width q) (save q M key d (GuessGuard.combine d I x).val) A) key d I x := by
  cases x with
  | none => rfl
  | some Y =>
    have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos _) hv
    have hw := WorkTransfer.room hq
    have hs : 14*q < 2^width q := hw
    obtain ⟨N,c⟩ := GuessUnion.execute_of_fits (b := 2^width q) (c := 5*q) hd hn hv
      (WorkMemory.widen (WorkMemory.words hm ha)) (.inr (by omega)) (by omega) (by omega)
      ((hw.of_le (by omega)).mono (by omega)) (WorkMemory.fits (hw.of_le (by omega)))
      (WorkMemory.records hg.diagonal (hw.of_le (by
        rw [Induce.length_vertices]; unfold Indexed.Data.vol at hv; omega)))
      (WorkMemory.bank hn hx (hw.of_le (by omega))) (WorkMemory.answer (hy Y rfl))
    rw [c.memory hd hn,WorkMemory.replace (hw.of_le (by omega))] at c
    simp only [Merge,GuessGuard.combine,Code.val_bind,Code.val_pure,hd.materialize,save]
    exact c

def entry (q i : ℕ) (M A : Mem) (d : Indexed.Data V) : Data 19 :=
  ⟨![0,0,0,0,0,0,0,0,0,0,0,0,q,d.vs.length,d.es.length,i,width q,0,0],pair (width q) M A⟩

omit [Fintype V] [DecidableEq V] in
theorem header (q i : ℕ) (M A : Mem) (d : Indexed.Data V) :
    LinkTransfer.Header (entry q i M A d) q i d.vs.length d.es.length (width q) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem bounded (hv : d.vol ≤ q) (hm : Words (width q) M) (ha : Words (width q) A)
    (hi : Fits (width q) (i+2*d.es.length)) : (entry q i M A d).Bounded (width q+1) := by
  have hw := WorkTransfer.room (q := q) (by unfold Indexed.Data.vol at hv; omega)
  have hq : Fits (width q) q := hw.of_le (by omega)
  unfold Indexed.Data.vol at hv
  have hn := hq.of_le (show d.vs.length ≤ q by omega)
  have he := hq.of_le (show d.es.length ≤ q by omega)
  have hz := hi.of_le (show i ≤ i+2*d.es.length by omega)
  refine ⟨?_,WorkMemory.widen (WorkMemory.words hm ha)⟩
  intro r
  apply Fits.mono (w := width q) _ (by omega)
  fin_cases r <;> first | exact fits_zero _ | exact hq | exact hn | exact he | exact hz | exact fits_self _

def Counters (q : ℕ) (B C : Mem) (key : V → ℕ) (H : Indexed.Data V) (R : Mask V)
    (b : ℕ) : Prop :=
  let h := (H.card R).val
  ∀ P, Words (TicketLoop.width h b) P → ∃ Q, TicketMachine.Computed (TicketLoop.width h b)
    (TicketLink.Step (h := h) (b := b) q key H R) P Q (B,none) (C,(H.disjoint R b).val)

def Search (q i : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (I R : Mask V) (b : ℕ) : Prop :=
  let H := (d.isolate I).val
  ∀ A, Words (width q) A → ∃ B C,
    LinkTransfer.Sent q i (entry q i M A d) M A B key d I R ∧
    TicketSearch.Computed q key H R b B C ∧ Counters q B C key H R b ∧
    Merge q (pair (width q) M C) (pair (width q) N C) key d I (H.disjoint R b).val

def Return (q i : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W : Mask V) (j : ℕ) (I : Mask V) : Prop :=
  if status d W j I = 0 then N = M else
  if status d W j I = 1 then GuessUnion.Written (width q) q 0 (5*q) M N key d I I else
    Search q i M N key d I (GuessGuard.stored M q key) (j-(d.card I).val)

theorem resume (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : WorkTransfer.Source q i M key d)
    (hx : BankAt M key I 0) (hr : BankAt M key (diff W I) (5*q)) (hj : j ≤ q) :
    Return q i M (deliver q M key d W j I) key d W j I := by
  have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw := WorkTransfer.room hq
  have he : GuessGuard.stored M q key = diff W I := by
    funext v
    rw [GuessGuard.stored,hr v]
    cases diff W I v <;> rfl
  simp only [Return,deliver,(GuessGuard.agreement d W j I hd).1,GuessGuard.residual,
    GuessGuard.resume,he]
  split
  · rfl
  split
  · obtain ⟨N,c⟩ := GuessUnion.execute_of_fits (b := 0) (c := 5*q) hd hn hv
      hm (.inl (by omega)) (by omega) (by omega) (hw.of_le (by omega)) (hw.of_le (by omega))
      hg.diagonal hx hx
    have eq : cup I I = I := by funext v; simp [cup]
    rw [c.memory hd hn,eq] at c
    exact c
  · intro A ha
    obtain ⟨B,t⟩ := LinkTransfer.execute hd hn hv hm ha hg hx hr
      (header q i M A d) (bounded hv hm ha hg.limit) rfl
    obtain ⟨C,u⟩ := TicketSearch.execute (hd.isolate I) hn ((d.isolate_vol I).trans hv)
      (show j-(d.card I).val ≤ q by omega) t.payload.ready
    refine ⟨B,C,t,u,TicketMachine.search u,?_⟩
    simp only [Code.val_bind,oracleFree]
    exact merge hd hn hv hm u.ready.words hg hx _ u.result

structure Tested (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W : Mask V) (g j : ℕ) (I : Mask V) : Prop where
  valid : d.Valid
  saved : ∃ T, GuessGuard.Prepared q M T key d W g j I ∧ N = deliver q T key d W j I
  trace : ∃ T i, GuessGuard.Prepared q M T key d W g j I ∧
    WorkTransfer.Source q i T key d ∧ Return q i T N key d W j I
  result : Reply N key (d.saveFirst oracleFree W j none I).val (5*q)
  frame : WritesIn M N (5*q) (6*q)
  words : Words (width q) N

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : WorkTransfer.Source q i M key d)
    (hx : BankAt M key I 0) (hw : BankAt M key W g)
    (lo : q ≤ g) (hi : g+q ≤ 3*q) (hj : j ≤ q) :
    ∃ N, Tested q M N key d W g j I := by
  obtain ⟨T,p⟩ := GuessGuard.prepare hd hn hv hm lo hi hj hg.diagonal hx hw
  have fr := p.frame hn
  have ht := hg.frame (N := T) (fun z h => fr z (.inr (by omega)))
  have xt := hx.frame hn.lt (fr.keep (.inl (by omega)))
  have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos _) hv
  have ho := (WorkTransfer.room hq).of_le (show 1 ≤ 14*q by omega)
  refine ⟨_,hd,⟨T,p,rfl⟩,⟨T,i,p,ht,resume hd hn hv p.fits ht xt p.out hj⟩,?_,?_,?_⟩
  change Reply _ key (d.tryGuess oracleFree W j I).val (5*q)
  all_goals unfold deliver
  all_goals cases (d.tryGuess oracleFree W j I).val with
    | none => first | exact fr | exact p.fits | intro _ e; cases e
    | some X =>
      obtain ⟨ans,pr,wt⟩ := Slots.put_spec p.fits ho hd hn (5*q) X
      first | exact fr.trans (pr.widen le_rfl (by omega)) | exact wt | rintro _ e; cases e; exact ans

end DFVS.Flat.GuessWork
