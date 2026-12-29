import Transfer

/-! # Saving the replies at a recursive call -/
namespace DFVS.Flat.Slots
open Cslib.WordRAM Induce Indexed.RecControl

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V}
  {q w i j s t : ℕ} {M N P : Mem} {x : Answer V}

/-- A failure has no payload. Only successful replies can be read. -/
def Reply (M : Mem) (key : V → ℕ) (x : Answer V) (i : ℕ) :=
  ∀ a, x = some a → BankAt M key a i

theorem Reply.frame (a : Reply M key x i) (hk : ∀ v, key v < q)
    (h : Keep M N i (i+q)) : Reply N key x i :=
  fun y e => (a y e).frame hk h

theorem spill (hd : d.Valid) (hn : Keys.Names key q) (h : Reply M key x s)
    (hg : GraphAt M key d i) (hsep : s+q ≤ t ∨ t+q ≤ s)
    (hdis : i+2*d.vs.length ≤ t ∨ t+q ≤ i) (hi : Fits w (i+2*d.vs.length))
    (hs : Fits w (s+q)) (ht : Fits w (t+q)) :
    ∃ N c, Moves w M N c ∧ c ≤ 9*d.vs.length+2 ∧
      WritesIn M N t (t+q) ∧ Reply N key x t := by
  cases x with
  | none => exact ⟨M,0,.nil _,by omega,fun _ _ => rfl,by intro _ h; contradiction⟩
  | some a =>
    obtain ⟨N,hN⟩ := Scatter.copy hd hn.lt hn.inj hsep hdis hi hs ht hg.diagonal (h a rfl)
    refine ⟨N,_,.bank hN,le_rfl,hN.frame,?_⟩
    rintro y h
    cases h
    exact hN.written

/-- An indexed output writes only its answer bank. -/
def publish (q : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V) : Answer V → Mem
  | none => M
  | some a => put M (7*q) q key d a

theorem published (hd : d.Valid) (hn : Keys.Names key q) (hm : Words w M) (ho : Fits w 1)
    (x : Answer V) :
    let N := publish q M key d x
    Reply N key x (7*q) ∧ WritesIn M N (7*q) (7*q+q) ∧ Words w N := by
  cases x with
  | none => exact ⟨by intro _ h; contradiction,fun _ _ => rfl,hm⟩
  | some a =>
    obtain ⟨hv,hf,hw⟩ := put_spec hm ho hd hn (7*q) a
    exact ⟨by intro b he; cases he; exact hv,hf,hw⟩

/-- A nonempty slot can be saved at the current pointer. -/
structure Space (w q j : ℕ) : Prop where
  pos : 0 < q
  above : stride q ≤ j
  room : Fits w (j+stride q)

theorem Space.enough (h : Space w q j) : Fits w (stride q) :=
  h.room.of_le (Nat.le_add_left _ _)

theorem Space.one (h : Space w q j) : Fits w 1 :=
  h.enough.of_le (by have := h.pos; unfold stride; omega)

theorem Space.small (h : Space w q j) : Fits w q :=
  h.enough.of_le (by unfold stride; omega)

theorem Space.load (h : Space w q j) (hv : d.vol ≤ q)
    (hg : GraphAt M key d i) (hl : j+8*q ≤ i)
    (hu : i+(pack key d).length ≤ j+stride q) :
    ∃ N, Moves w M N (6*(pack key d).length+2) ∧
      GraphAt N key d (8*q) ∧ Keep M N (stride q) (j+stride q) := by
  have ht := length_le key d
  have hj := h.above
  unfold stride at hj
  obtain ⟨N,hN⟩ := Copy.copy (j := 8*q) hg (by omega)
    (h.room.of_le hu) (h.enough.of_le (by unfold stride; omega))
  exact ⟨N,.block hN,hN.written.held,
    fun z lo _ => hN.written.away z (.inr (by unfold stride at lo; omega))⟩

theorem Space.answer (h : Space w q j) (hd : d.Valid) (hn : Keys.Names key q)
    (hg : GraphAt M key d i) (hl : j+8*q ≤ i)
    (hu : i+(pack key d).length ≤ j+stride q)
    (hs : s+q ≤ t ∨ t+q ≤ s) (he : s+q ≤ j+8*q) (ht : t+q ≤ j+8*q)
    (ans : Reply M key x s) :
    ∃ N c, Moves w M N c ∧ c ≤ 9*d.vs.length+2 ∧
      WritesIn M N t (t+q) ∧ Reply N key x t := by
  rw [length_pack] at hu
  exact spill hd hn ans hg hs (.inr (ht.trans hl)) (h.room.of_le (by omega))
    (h.room.of_le (by unfold stride; omega)) (h.room.of_le (by unfold stride; omega))

end DFVS.Flat.Slots
