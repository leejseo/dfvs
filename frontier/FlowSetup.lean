import FlowData

/-!
# Exact initialization of the indexed flow machine

The wire number is the position of an address in the enumeration.
It identifies a word of the flow array independently of both endpoints.
The two orientations of a wire refer to this same word.
-/
namespace DFVS.Flat.FlowSetup
open Function RamFlow
open Induce (Mem)
open FlowData (wire rows)

variable {V E : Type} {L : List E} {vs : List V} [DecidableEq E]

theorem wire_injective (fb : ℕ) (he : Enum L) : Injective (wire fb L) := by
  intro e f h
  exact (List.idxOf_inj (he.all e)).mp (Nat.add_left_cancel h)

theorem wire_range (fb : ℕ) (he : Enum L) (e : E) :
    fb ≤ wire fb L e ∧ wire fb L e < fb+L.length :=
  ⟨Nat.le_add_right ..,Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr (he.all e)) fb⟩

theorem wire_at (fb : ℕ) (he : Enum L) (j : ℕ) (h : j < L.length) :
    wire fb L L[j] = fb+j := by
  rw [wire,he.nodup.idxOf_getElem j h]

theorem holds_iff (M : Mem) (fb : ℕ) (he : Enum L) (f : E → ℕ) :
    Cslib.WordRAM.Block.HoldsList fb (L.map f) M ↔ ∀ e, M (wire fb L e) = f e := by
  constructor
  · intro h e
    have hi := List.idxOf_lt_length_iff.mpr (he.all e)
    have hz := h.get (L.idxOf e) (by rwa [List.length_map])
    rw [List.getElem_map,List.getElem_idxOf] at hz
    exact hz
  · intro h j
    have hi : j.val < L.length := by
      have ht : j.val < (L.map f).length := j.isLt
      exact ht.trans_eq (List.length_map f)
    change M (fb+j.val) = (L.map f)[j.val]
    rw [List.getElem_map,← wire_at fb he j.val hi]
    exact h _

/-- One physical store at the shared wire address represents one
point update, even for parallel wires. -/
theorem write_word {M : Mem} {fb : ℕ} {f : E → ℕ} (he : Enum L)
    (hm : Cslib.WordRAM.Block.HoldsList fb (L.map f) M) (e : E) (x : ℕ) :
    Cslib.WordRAM.Block.HoldsList fb (L.map (update f e x))
      (update M (wire fb L e) x) := by
  rw [holds_iff _ _ he] at hm ⊢
  intro a
  by_cases h : a = e
  · subst a; simp
  rw [update_of_ne ((wire_injective fb he).ne h),update_of_ne h,hm]

variable [DecidableEq V] (g : Flow.Network V E)

def ready (vs : List V) (L : List E) (start : E → ℕ) (p : ℕ) : State V E :=
  (p,.clear vs,⟨rows g L,start,fun _ => none⟩)

def ticks (vs : List V) (L : List E) (p : ℕ) :=
  (p+1)*(4*vs.length+2*L.length+3)

private theorem wipe (vs : List V) (L : List E) (start : E → ℕ) (p : ℕ) (xs : List V) :
    (step g vs L start)^[xs.length+1] (p,.wipe xs,blank) = (p,.load L,blank) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    have eq : update (fun _ : V => ([] : List (Dart E))) v [] = fun _ => [] := by
      funext u
      by_cases h : u = v <;> simp [h]
    rw [List.length_cons,iterate_succ_apply,step]
    simp only [blank,eq] at ih ⊢
    exact ih

private theorem load (vs : List V) (L : List E) (start : E → ℕ) (p : ℕ) (xs : List E)
    (R : Rows V E) (f : E → ℕ) :
    (step g vs L start)^[xs.length+1] (p,.load xs,⟨R,f,fun _ => none⟩) =
      (p,.clear vs,⟨xs.foldl (loadWire g) R,fun e => if e ∈ xs then start e else f e,
        fun _ => none⟩) := by
  induction xs generalizing R f with
  | nil => simp; rfl
  | cons e xs ih =>
    have eq : (fun a => if a ∈ e::xs then start a else f a) =
        (fun a => if a ∈ xs then start a else update f e (start e) a) := by
      funext a
      by_cases h : a = e
      · subst a; simp
      simp [h]
    rw [List.length_cons,iterate_succ_apply,List.foldl_cons,eq]
    exact ih (loadWire g R e) (update f e (start e))

theorem setup (_hv : Enum vs) (he : Enum L) (start : E → ℕ) (p : ℕ) :
    (step g vs L start)^[vs.length+L.length+2] (initial vs p blank) =
      ready g vs L start p := by
  have e : (fun a => if a ∈ L then start a else 0) = start := by
    funext a; rw [if_pos (he.all a)]
  rw [show vs.length+L.length+2 = (L.length+1)+(vs.length+1) by omega,
    iterate_add_apply,initial,wipe]
  have h := load g vs L start p L (fun _ => []) (fun _ => 0)
  rw [e] at h
  exact h

theorem run_eq (hv : Enum vs) (he : Enum L) (start : E → ℕ) (p : ℕ) :
    RamFlow.run g vs L start p blank = (step g vs L start)^[ticks vs L p]
      (ready g vs L start p) := by
  rw [RamFlow.run,deadline,Nat.add_comm,iterate_add_apply,setup g hv he]
  rfl

variable [Fintype V]

theorem safe (hv : Enum vs) (he : Enum L) (start : E → ℕ) (p : ℕ)
    (hs : ∀ e, start e ≤ g.cap e) :
    Safe g vs.length L.length p (ready g vs L start p) := by
  rw [← setup g hv he]
  exact safe_iterate hv L start hs p _

end DFVS.Flat.FlowSetup
