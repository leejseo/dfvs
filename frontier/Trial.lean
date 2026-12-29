import Search

/-!
# One leaf of the machine's search tree

The machine raises one offending label and restarts the scan. The proof
uses the remaining sum of the available increments as a variant. No such
sum, witness, iteration bound or list of masks is stored by the machine.
-/
namespace DFVS.Flat.Search
open Cslib.WordRAM Indexed.Relax

variable {n w k d r i a b u : ℕ} {es : List (Fin n × Fin n)}
  {c : Fin n → ℕ} {M : Memory}

/-- Success, with the actual certificate in the final memory. -/
def Solved (es : List (Fin n × Fin n)) (X : Finset (Fin n)) : Post :=
  fun z => z.pc = 50 ∧ z.data.regs 1 = 1 ∧ ∃ f, Layout z.data.mem es f ∧
    Good es f ∧ deletions f = X ∧ ∀ v, f v ≤ 2*n+2

theorem Solved.sound {X : Finset (Fin n)} {z : Machine} (h : Solved es X z) :
    FVS (Indexed.relation n es) X := by
  obtain ⟨_,_,f,_,hg,rfl,_⟩ := h
  exact hg.feasible

def Result (es : List (Fin n × Fin n)) (k d r : ℕ) (X : Finset (Fin n)) : Post :=
  fun z => Solved es X z ∨
    (¬ FVS (Indexed.relation n es) X) ∧ ∃ M c i a b u, Layout M es c ∧ deletions c = X ∧
      z = ⟨26,bank M n es.length k d r i a b u⟩

private theorem scan (hw : Bounds w n es.length) (hm : Layout M es c) (hc : Inv es c)
    (t : ℕ)
    (again : ∀ x y, (x,y) ∈ es → 0 < c x → 0 < c y → c x ≤ c y → c y < 2*n+2 →
      ∀ j, To w 12 (bank (Function.update M (x.val+3) (c y+1)) n es.length k d r
        j (c x) (c y+1) (x.val+3)) (Result es k d r (deletions c)) t)
    (xs : List (Fin n × Fin n))
    (part : ∀ e ∈ xs, e ∈ es) (ok : Good xs c → Good es c)
    (hi : n+2+2*es.length = i+2*xs.length) (hs : Segment M i (endpoints xs)) :
    To w 13 (bank M n es.length k d r i a b u) (Result es k d r (deletions c))
      (t+13*xs.length+1) := by
  induction xs generalizing i a b u with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hi ⊢
    refine yes (c := .eq 3 2) (j := 50) rfl hi.symm ?_
    exact To.stop (.inl ⟨rfl,rfl,c,hm,ok (by simp [Good]),rfl,hc.small⟩)
  | cons pair xs ih =>
    rcases pair with ⟨x,y⟩
    rw [List.length_cons, Nat.mul_succ] at hi ⊢
    rw [← Nat.add_assoc t]
    have he := part (x,y) (by simp)
    have hlt : i < n+2+2*es.length := by omega
    change Segment M i ((x.val+3)::(y.val+3)::endpoints xs) at hs
    obtain ⟨hx,hs⟩ := hs.cons
    obtain ⟨hy,hs⟩ := hs.cons
    have rest (pass : c x = 0 ∨ c y = 0 ∨ c y < c x) :=
      ih (a := c x) (b := c y) (u := x.val+3) (i := i+1+1)
        (fun e h => part e (by simp [h])) (by
          intro good
          apply ok
          intro v z h
          rcases List.mem_cons.mp h with h|h
          · cases h; exact pass
          · exact good v z h) (by omega) hs
    refine no (c := .eq 3 2) (j := 50) rfl hlt.ne ?_
    refine inc rfl (hw.last.of_le (by omega)) ?_
    refine loadU rfl hx ?_
    refine source rfl (hm.get x) ?_
    refine inc rfl (hw.last.of_le (by omega)) ?_
    refine target rfl hy ?_
    refine loadB rfl (hm.get y) ?_
    by_cases ha : c x = 0
    · refine yes (c := .eq 4 0) (j := 13) rfl ha ?_
      exact To.mono (by omega) (rest (.inl ha))
    refine no (c := .eq 4 0) (j := 13) rfl ha ?_
    by_cases hb : c y < c x
    · refine yes (c := .lt 5 4) (j := 13) rfl hb ?_
      exact To.mono (by omega) (rest (.inr (.inr hb)))
    refine no (c := .lt 5 4) (j := 13) rfl hb ?_
    by_cases h : c y = 2*n+2
    · refine yes (c := .eq 5 10) (j := 26) rfl h ?_
      exact To.stop (.inr ⟨hc.reject he (by omega) (by omega) h.ge,M,c,_,_,_,_,hm,rfl,rfl⟩)
    have hv := lt_of_le_of_ne (hc.small y) h
    refine no (c := .eq 5 10) (j := 26) rfl h ?_
    refine raiseB rfl (hw.ceiling.of_le hv) ?_
    refine putRank rfl ?_
    refine jump (j := 12) rfl ?_
    exact To.mono (by omega) (again x y he (by omega) (by omega) (by omega) hv _)

def work (n m : ℕ) := (13*m+2)*(n*(2*n+2)+1)

theorem trial (hw : Bounds w n es.length) (hm : Layout M es c) (hc : Inv es c) :
    To w 12 (bank M n es.length k d r i a b u) (Result es k d r (deletions c))
      (work n es.length) := by
  suffices aux : ∀ q, room c ≤ q →
      To w 12 (bank M n es.length k d r i a b u) (Result es k d r (deletions c))
        ((13*es.length+2)*(q+1)) from aux _ (room_le _)
  intro q
  induction q using Nat.strong_induction_on generalizing M c i a b u with
  | h q ih =>
    intro hq
    rw [Nat.mul_succ,← Nat.add_assoc]
    refine beginScan rfl ?_
    refine scan hw hm hc ((13*es.length+2)*q) ?_ es (fun _ h => h) id rfl hm.arcs
    intro x y he hx hy hle hb j
    have hlt := lt_of_lt_of_le (room_lt hc he hx hy hle hb) hq
    have hs := ih _ hlt (c := raiseAt c x y) (i := j) (a := c x) (b := c y+1) (u := x.val+3)
      (hm.set x (c y+1)) (hc.raiseAt he hx hy hb) le_rfl
    rw [deletions_raiseAt hx y] at hs
    exact To.mono (Nat.mul_le_mul_left _ hlt) hs

end DFVS.Flat.Search
