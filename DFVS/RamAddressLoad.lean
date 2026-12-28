import DFVS.RamAddress
import DFVS.RamLoad

/-!
# Direct-address elimination of duplicate arcs

The scratch bank can contain arbitrary words, and only the addresses of
the supplied input are touched. The output list agrees in order with the
one produced by the indexed loader, even on repeated pairs and loops.
-/
namespace DFVS.RamAddress
open Function Indexed
variable {n : ℕ} {K : Type} (p : K ↪ Addr n)

abbrev Scratch (n : ℕ) := Bank n (Addr n)

def test (m : Scratch n) (k : K) : Bool := decide (lookup p m k = bit n true)

@[simp] theorem test_write (m : Scratch n) (k : K) (b : Bool) :
    test p (write p m k (bit n b)) k = b := by
  simp [test,lookup,write,(bit n).injective.eq_iff]

theorem test_other (m : Scratch n) (k : K) (b : Bool) (j : K) (h : j ≠ k) :
    test p (write p m k (bit n b)) j = test p m j := by
  simp only [test,lookup,write_other _ _ _ _ _ (p.injective.ne h)]
  rfl

private def clear (m : Scratch n) (k : K) := write p m k (bit n false)

private def emit (s : Scratch n × List K) (k : K) :=
  if test p s.1 k then s else (write p s.1 k (bit n true), k :: s.2)

def dedup (m : Scratch n) (L : List K) : Code (Scratch n × List K) := do
  let r ← Code.scan (clear p) L m
  Code.scan (emit p) L (r,[])

theorem dedup_time (m : Scratch n) (L : List K) :
    (dedup p m L).time = 2*L.length+3 := by
  simp only [dedup,Code.time_bind,Code.time_scan]
  omega

theorem dedup_outside (m : Scratch n) (L : List K) (a : Addr n)
    (h : ∀ k ∈ L, a ≠ p k) : (dedup p m L).val.1 a = m a := by
  have hc : L.foldl (clear p) m a = m a := by
    induction L generalizing m with
    | nil => rfl
    | cons k L ih =>
      rw [List.foldl_cons,ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      exact write_other _ _ _ _ _ (h k (List.mem_cons_self ..))
  have he (s : Scratch n × List K) : (L.foldl (emit p) s).1 a = s.1 a := by
    clear hc
    induction L generalizing s with
    | nil => rfl
    | cons k L ih =>
      rw [List.foldl_cons,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      unfold emit
      split
      · rfl
      exact write_other _ _ _ _ _ (h k (List.mem_cons_self ..))
  simp only [dedup,Code.val_bind,Code.val_scan,he,hc]

private theorem clear_test (L : List K) (m : Scratch n) (k : K)
    (h : k ∈ L ∨ test p m k = false) :
    test p (L.foldl (clear p) m) k = false := by
  induction L generalizing m with
  | nil => exact h.resolve_left (List.not_mem_nil)
  | cons j L ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases e : k = j
    · exact Or.inr (by simp [e,clear])
    rw [clear,test_other _ _ _ _ _ e]
    rwa [List.mem_cons,or_iff_right e] at h

variable [DecidableEq K]

private def step (s : Mask K × List K) (k : K) :=
  if s.1 k then s else (update s.1 k true,k::s.2)

private theorem emit_refines (L : List K) (m : Scratch n) (t : Mask K) (out : List K)
    (h : ∀ k ∈ L, test p m k = t k) :
    (L.foldl (emit p) (m,out)).2 = (L.foldl step (t,out)).2 := by
  induction L generalizing m t out with
  | nil => rfl
  | cons k L ih =>
    have he := h k (List.mem_cons_self ..)
    rw [List.foldl_cons,List.foldl_cons]
    simp only [emit,step,he]
    split
    · exact ih m t out (fun j hj => h j (List.mem_cons_of_mem _ hj))
    apply ih
    intro j hj
    by_cases e : j = k
    · simp [e]
    rw [test_other _ _ _ _ _ e,update_of_ne e,h j (List.mem_cons_of_mem _ hj)]

private theorem zero_clear (L : List K) :
    L.foldl (fun (s : Mask K) k => update s k false) zero = zero := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    have he : update (zero : Mask K) k false = zero := by
      funext j
      by_cases hj : j = k <;> simp [zero,hj]
    rw [List.foldl_cons,he,ih]

/-- Exact equality with the arc list used by the solver. The initial RAM
may have nonzero words even at addresses that are read during loading. -/
theorem dedup_load (m : Scratch n) (es : List (Fin n × Fin n)) :
    (dedup (pair (root n)) m es).val.2 = (Data.load n es).val.es := by
  let q := pair (root n)
  simp only [dedup,Code.val_bind,Code.val_scan,Data.load,Data.loadFrom,Code.val_pure]
  change (es.foldl (emit q) (es.foldl (clear q) m,[])).2 =
    (es.foldl step (es.foldl (fun s k => update s k false) zero,[])).2
  rw [zero_clear]
  exact emit_refines q _ _ _ _ (fun k hk => clear_test q es m k (Or.inl hk))

end DFVS.RamAddress
