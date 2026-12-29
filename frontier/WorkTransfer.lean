import WorkMemory
import TicketSearch
import Scatter

/-! # Passing a graph and a forbidden set to the ticket program -/
namespace DFVS.Flat.WorkTransfer
open Cslib.WordRAM
open WorkMemory (pair upper)
open Induce (Mem arcs vertices)
open Slots (BankAt Words width)
open Indexed (Mask)

variable {V : Type} {M A B N : Mem} {key : V → ℕ} {q i : ℕ}
  {d : Indexed.Data V} {I R : Mask V}

def cost (d : Indexed.Data V) :=
  (12*d.vs.length+2) + GuessIsolate.cost d + (9*d.vs.length+2)

def shift (q : ℕ) := 2^width q

structure Source (q i : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V) : Prop where
  diagonal : Block.HoldsList (8*q) (vertices key d) M
  records : Block.HoldsList i (arcs key d) M
  after : 8*q ≤ i
  limit : Fits (width q) (i+2*d.es.length)

theorem Source.frame (h : Source q i M key d) (e : ∀ z, 8*q ≤ z → N z = M z) :
    Source q i N key d :=
  ⟨h.diagonal.frame (fun z l _ => e z l),
    h.records.frame (fun z l _ => e z (h.after.trans l)),h.after,h.limit⟩

theorem room (hq : 0 < q) : Fits (width q) (14*q) :=
  (Slots.room hq (i := 0) (by omega)).of_le (Nat.le_add_right _ _)

structure Sent (q i : ℕ) (M A B : Mem) (key : V → ℕ) (d : Indexed.Data V) (I R : Mask V) :
    Prop where
  ready : TicketSearch.Ready q key (d.isolate I).val R B
  trace :
    let w := width q
    let s := shift q
    ∃ P T,
      Copy.Copied (w+1) (pair w M A) P (8*q) (s+8*q) (vertices key d) ∧
      GuessIsolate.Built (w+1) q i (s+8*q+2*d.vs.length) 0 P T key d I ∧
      Scatter.Copied (w+1) T (pair w M B) key d R q (8*q) (5*q) (s+14*q)

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (ha : Words (width q) A) (hg : Source q i M key d)
    (hx : BankAt M key I 0) (hr : BankAt M key R (5*q)) :
    ∃ B, Sent q i M A B key d I R := by
  let w := width q
  let s := 2^w
  let Z := pair w M A
  have hz : Words w Z := WorkMemory.words hm ha
  have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos _) hv
  have h := room hq
  have hw : Fits (w+1) (s+28*q) := WorkMemory.fits (by
    have := Slots.room hq (i := 1) (by omega)
    unfold Slots.stride at this
    exact this.of_le (by omega))
  have hs : 14*q < s := h
  have len := Induce.length_vertices key d
  have ar := CheckCycle.size key d
  have hi : i+2*d.es.length < s := hg.limit
  unfold Indexed.Data.vol at hv
  have vr : Block.HoldsList (8*q) (vertices key d) Z :=
    WorkMemory.records hg.diagonal (h.of_le (by omega))
  have er : Block.HoldsList i (arcs key d) Z :=
    WorkMemory.records hg.records (by rw [ar]; exact hg.limit)
  have ix : BankAt Z key I 0 := WorkMemory.bank hn hx (h.of_le (by omega))
  have rr : BankAt Z key R (5*q) := WorkMemory.bank hn hr (h.of_le (by omega))
  obtain ⟨P,c⟩ := Copy.copy (j := s+8*q) vr (.inl (by omega)) (hw.of_le (by omega))
    (hw.of_le (by omega))
  have pt : ∀ z, z < s → P z = Z z := fun z l => c.written.away z (.inl (by omega))
  have wp := Slots.pack_fits hz c.written (fun z hz =>
    h.of_le ((Slots.small hn.lt d _ (List.mem_append.mpr (.inl hz))).le.trans (by omega)))
  have ep := er.frame (mem' := P) (fun z _ u => pt z (by omega))
  have ip := ix.frame hn.lt (N := P) (fun z _ u => pt z (by omega))
  obtain ⟨T,f⟩ := GuessIsolate.execute hn (WorkMemory.widen wp) ep ip (j := s+8*q+2*d.vs.length)
    (by omega) (by omega) (by omega) (hw.of_le (by omega))
  have wt := Slots.pack_fits wp f.written (fun z hz =>
    h.of_le ((Slots.small hn.lt (d.isolate I).val _ (List.mem_append.mpr (.inr hz))).le.trans
      (by omega)))
  have tt : ∀ z, z < s → T z = Z z := fun z l =>
    (f.frame z (.inl (by omega))).trans (pt z l)
  have vt := vr.frame (mem' := T) (fun z _ u => tt z (by omega))
  have rt := rr.frame hn.lt (N := T) (fun z _ u => tt z (by omega))
  obtain ⟨N,r⟩ := Scatter.copy hd hn.lt hn.inj (t := s+14*q)
    (.inl (by omega)) (.inl (by omega)) (hw.of_le (by omega))
    (hw.of_le (by omega)) (hw.of_le (by omega)) vt rt
  have wn : Words w N := by
    intro z
    by_cases a : ∃ v, z = key v+(s+14*q)
    · obtain ⟨v,rfl⟩ := a
      rw [r.written v]
      exact h.of_le ((Bool.toNat_le _).trans (by omega))
    rw [r.untouched _ (fun v e => a ⟨v,e⟩)]
    exact wt z
  have eq : N = pair w M (upper w N) :=
    WorkMemory.split (fun z l => (r.frame z (.inl (by change z < s at l; omega))).trans
      ((tt z l).trans (WorkMemory.low l)))
  refine ⟨upper w N,⟨fun z => wn _,?_,?_⟩,P,T,c,f,?_⟩
  · have v' := c.written.held.frame (mem' := N) (fun z l u =>
      (r.frame z (.inl (by omega))).trans (f.frame z (.inl (by omega))))
    have e' := f.records.frame (mem' := N) (fun z _ u => r.frame z (.inl (by rw [CheckCycle.size] at u; have := GuessIsolate.size_le d I; omega)))
    have eq' : (d.isolate I).val.vs = d.vs := by rw [Indexed.Data.val_isolate]
    apply CheckCycle.join
    · rw [vertices,eq']
      exact WorkMemory.shifted v'
    · rw [CheckCycle.offset,eq']
      rw [Nat.add_assoc s] at e'
      exact WorkMemory.shifted e'
  · intro v
    change N (s+(key v+14*q)) = _
    rw [show s+(key v+14*q) = key v+(s+14*q) by omega]
    exact r.written v
  · change Scatter.Copied (w+1) T (pair w M (upper w N)) key d R q (8*q) (5*q) (s+14*q)
    rw [← eq]
    exact r

end DFVS.Flat.WorkTransfer
