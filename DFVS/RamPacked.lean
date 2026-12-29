import DFVS.RamLimb
import DFVS.RamArrayStack
import DFVS.RamBuckets
import DFVS.RamCertificate

/-!
# From a raw arc list to a certificate vector

The outer program uses source buckets at input and a vector of decreasing
labels at output. Its stack is the array of live return frames. Decoding
a certificate by its zero entries recovers the set computed by the solver.
-/

namespace DFVS.Indexed.Packed
open Compression

section Output
variable {n : ℕ}

/-- A failed search needs no certificate. -/
def finish (d : Data (Fin n)) : Option (Mask (Fin n)) → Code (Option (Vector ℕ n))
  | none => pure none
  | some X => do
    let z ← Certificate.build d X
    return some z

theorem finish_spec {d : Data (Fin n)} (hd : d.Valid) (x : Option (Mask (Fin n)))
    (hx : ∀ X, x = some X → FVS d.rel (read X)) :
    (finish d x).val.map (read ∘ Certificate.mask) = x.map read ∧
    (finish d x).time ≤ 162*d.vol ∧
    ∀ z, (finish d x).val = some z → Certificate.Good d.es z ∧
      ∀ v, z.get v ≤ 2*n+2 := by
  cases x with
  | none =>
    simp only [finish,Code.val_pure,Code.time_pure,Option.map_none,reduceCtorEq,
      false_implies,implies_true,and_true,true_and]
    unfold Data.vol
    omega
  | some X =>
    simp only [finish,Code.val_bind,Code.val_pure,Code.time_bind,Code.time_pure,
      Option.map_some,Function.comp_apply,Certificate.mask_build,Option.some.injEq]
    refine ⟨trivial,?_,?_⟩
    · have := Certificate.time_build hd X
      unfold Data.vol at *
      omega
    rintro z rfl
    exact ⟨Certificate.good hd (hx _ rfl),Certificate.small hd X⟩

end Output

variable (n : ℕ) (es : List (Fin n × Fin n)) (k : ℕ)

def program : Code (Option (Vector ℕ n)) := do
  let d ← (Buckets.load n es).certify Data.Valid (Buckets.load_valid n es)
  let x ← @Data.solveValid _ d.property.dictionary _ d.val d.property oracleFree k
  finish d.val x

private theorem budget {a b c : ℕ} (ha : a ≤ 16*(n+es.length+1))
    (hb : b ≤ 2^(k*logStar k + 263*(k+1))*(n+es.length+1))
    (hc : c ≤ 162*(n+es.length+1)) :
    a + (b+c+1) + 1 ≤ bound n es.length k := by
  let e := k*logStar k + 263*(k+1)
  have hle : e+1 ≤ k*logStar k + 264*(k+1) := by
    clear ha hb hc
    unfold e
    omega
  have h : 256*(n+es.length+1) ≤ 2^e*(n+es.length+1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 8 ≤ e by unfold e; omega))
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
  rw [pow_succ,mul_right_comm]
  change b ≤ 2^e*(n+es.length+1) at hb
  clear hle
  omega

/-- The certificate is valid for the original list. Its zero entries
form a minimum feedback vertex set whenever the search succeeds. -/
theorem program_spec :
    Minimum (relation n es) k
      ⟨(program n es k).val.map (read ∘ Certificate.mask),(program n es k).time⟩ ∧
    (program n es k).time ≤ bound n es.length k ∧
    ∀ z, (program n es k).val = some z → Certificate.Good es z ∧
      ∀ v, z.get v ≤ 2*n+2 := by
  let d := ((Buckets.load n es).certify Data.Valid (Buckets.load_valid n es)).val
  have hc := Code.certify_spec (Buckets.load n es) Data.Valid (Buckets.load_valid n es)
  have he : d.val = (Buckets.load n es).val := hc.1
  have hv : d.val.vol ≤ n+es.length+1 := by rw [he]; exact Buckets.load_vol _ _
  have hr : d.val.rel = relation n es := by rw [he]; exact Buckets.load_rel _ _
  have hd : d.property.dictionary = (inferInstance : Fintype (Fin n)) := Subsingleton.elim _ _
  let r := d.val.solveValid d.property oracleFree k
  have hw := d.property.solveValid_spec oracleFree_spec k
  have hout := finish_spec d.property r.val (fun X hx =>
    (hw.1.1.1 (read X) (congrArg (Option.map read) hx)).2)
  simp only [program,Code.val_bind,Code.time_bind,hc.2]
  dsimp only [d] at hd
  rw [hd]
  refine ⟨?_,?_,?_⟩
  · erw [hout.1,← hr]
    exact hw.1
  · exact budget n es k (Buckets.load_time _ _)
      (hw.2.trans (Nat.mul_le_mul_left _ hv))
      (hout.2.1.trans (Nat.mul_le_mul_left _ hv))
  intro z hz
  obtain ⟨hg,hs⟩ := hout.2.2 z hz
  refine ⟨hg.transfer ?_,hs⟩
  intro u v huv
  change d.val.rel u v
  rw [hr]
  exact huv

theorem fits : (program n es k).time < 2^(Size.bits ⟨n,es.length,k⟩) :=
  (program_spec n es k).2.1.trans_lt (Size.clock_fit ⟨n,es.length,k⟩)

/-- The dispatcher returns the answer and the number of ticks taken. -/
def solve : Option (Vector ℕ n) × ℕ :=
  ArrayStack.runWith (Control.ones (Size.bits ⟨n,es.length,k⟩))
    (program n es k) (fits n es k)

theorem solve_eq : solve n es k = ((program n es k).val,(program n es k).time) :=
  ArrayStack.runWith_eq _ _ _

theorem solve_spec :
    Minimum (relation n es) k
      ⟨(solve n es k).1.map (read ∘ Certificate.mask),(solve n es k).2⟩ ∧
    (solve n es k).2 ≤ bound n es.length k ∧
    ∀ z, (solve n es k).1 = some z → Certificate.Good es z ∧
      ∀ v, z.get v ≤ 2*n+2 := by
  rw [solve_eq]
  exact program_spec n es k

/-- The elapsed time is exactly the first halt of the array machine.
The label and optimality assertions concern its actual return value. -/
theorem first_halt :
    let w := Size.bits ⟨n,es.length,k⟩
    let run := fun i : ℕ =>
      (ArrayStack.tickAt (Control.ones w))^[i] (ArrayStack.start w (program n es k))
    let (ans,t) := solve n es k
    t ≤ bound n es.length k ∧ run t = .done ans ∧
    (∀ i < t, run i ≠ .overflow ∧ ∀ y, run i ≠ .done y) ∧
    (∀ z, ans = some z →
      let X := read (Certificate.mask z)
      Certificate.Good es z ∧ (∀ v, z.get v ≤ 2*n+2) ∧ X.card ≤ k ∧
        FVS (relation n es) X ∧ ∀ Y, FVS (relation n es) Y → X.card ≤ Y.card) ∧
    (ans = none → ∀ Y, Y.card ≤ k → ¬ FVS (relation n es) Y) := by
  rw [solve_eq]
  obtain ⟨⟨⟨hy,hn⟩,hm⟩,ht,hz⟩ := program_spec n es k
  have hf := ArrayStack.first (Control.ones _) (program n es k) (fits n es k)
  refine ⟨ht,hf.1,hf.2,fun z h => ?_,fun h => hn (by simp [h])⟩
  have he := congrArg (Option.map (read ∘ Certificate.mask)) h
  exact ⟨(hz z h).1,(hz z h).2,(hy _ he).1,(hy _ he).2,hm _ he⟩

/-- The label at every original vertex fits the same word width as
the array dispatcher. -/
theorem certificate_fits {z : Vector ℕ n} (hz : (solve n es k).1 = some z) (v : Fin n) :
    z.get v < 2^(Size.bits ⟨n,es.length,k⟩) := by
  have hs := ((solve_spec n es k).2.2 z hz).2 v
  have hp : 2 ≤ 2^(k*logStar k+264*(k+1)) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k*logStar k + 264*(k+1) by omega)
  refine lt_of_le_of_lt ?_ (Size.clock_fit ⟨n,es.length,k⟩)
  exact le_trans (by omega : z.get v ≤ 2*(n+es.length+1))
    (Nat.mul_le_mul_right _ hp)

/-- Exact weighted array access count for the run, including the
loading and certificate stages. -/
theorem stack_cost (put get drop : ℕ) :
    let w := Size.bits ⟨n,es.length,k⟩
    let high := Control.ones w
    let p := program n es k
    let t := (solve n es k).2
    ArrayStack.bill (ArrayStack.tickAt high) (ArrayStack.cellOps high put get drop)
      t (ArrayStack.start w p) = ArrayStack.calls p * (put + get + drop) ∧
    2*ArrayStack.calls p + 1 ≤ t := by
  rw [solve_eq]
  exact ⟨ArrayStack.cell_ops_exact _ _ ((ArrayStack.depth_lt_time _).trans
    (fits n es k)) _ _ _,ArrayStack.calls_bound _⟩

theorem linear (h : 0 < n + es.length) :
    (solve n es k).2 ≤ 2^(k*logStar k+265*(k+1))*(n+es.length) := by
  refine (solve_spec n es k).2.1.trans ?_
  unfold bound
  refine (Nat.mul_le_mul_left _ (show n+es.length+1 ≤ 2*(n+es.length) by omega)).trans ?_
  rw [← mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- Clip before sizing the machine. On a small graph even a very large
budget needs no more space for counters than the vertex count does. -/
def capped := solve n es (min k n)

theorem capped_spec :
    Minimum (relation n es) k
      ⟨(capped n es k).1.map (read ∘ Certificate.mask),(capped n es k).2⟩ ∧
    (capped n es k).2 ≤ bound n es.length (min k n) ∧
    bound n es.length (min k n) ≤ bound n es.length k ∧
    ∀ z, (capped n es k).1 = some z → Certificate.Good es z ∧
      ∀ v, z.get v ≤ 2*n+2 := by
  obtain ⟨⟨⟨hy,hn⟩,hm⟩,ht,hz⟩ := solve_spec n es (min k n)
  have hk : min k n ≤ k := min_le_left _ _
  refine ⟨⟨⟨fun X h => ⟨(hy X h).1.trans hk,(hy X h).2⟩,?_⟩,hm⟩,ht,?_,hz⟩
  · intro h X hX
    have hx : X.card ≤ n := by simpa using Finset.card_le_univ X
    exact hn h X (le_min hX hx)
  · apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.add_le_add (Nat.mul_le_mul hk (logStar_mono hk))
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk))

/-- Run a short-word counter in parallel with the array solver. At the
first halt the counter gives the exact number of indexed transitions.
The cursor bound applies to every original budget. -/
theorem capped_clock :
    let s := Size.mk n es.length (min k n)
    let t := (capped n es k).2
    Limb.count s < 2^(9+2*Limb.width s) ∧
    ∀ x y scratch : Limb.Scalar s,
      let a := Limb.initStep^[Limb.count s] (Limb.seed x y)
      Limb.value ((Limb.serialStep a.ones)^[t*Limb.count s]
        (a.zeros,Limb.start scratch)).1 = t ∧
      Limb.count s + t*Limb.count s ≤ 2^(s.k*logStar s.k+274*(s.k+1))*s.volume := by
  let s := Size.mk n es.length (min k n)
  let t := (capped n es k).2
  have ht : t ≤ s.limit := (capped_spec n es k).2.1
  refine ⟨Limb.cursor_bound s (min_le_right k n),fun x y scratch => ?_⟩
  have run := Limb.serial_from_scratch s (Control.ones _) (program n es (min k n))
    (WordRAM.emptyBank _) x y scratch t ht
  rw [WordRAM.stepAt_eq,WordRAM.run _ _ (ht.trans_lt s.clock_fit)] at run
  exact run

end DFVS.Indexed.Packed
