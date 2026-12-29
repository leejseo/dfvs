import Solve

/-!
# Time, address space and comparison with the indexed algorithm

The depth-first program uses the same rank format as the verifier. Its
instruction bound depends on a sum of binomial coefficients. A separate
estimate gives the indexed deadline on a stated range of graph sizes.
-/
namespace DFVS.Flat.Search
open Cslib.WordRAM Indexed.Relax

variable {n : ℕ}

theorem address_capacity (n m : ℕ) : 2^width n m ≤ 4*(n+m+1) := by
  rw [width,pow_add,Nat.mul_comm]
  exact Nat.mul_le_mul_left 4 (Nat.log2_self_le (by omega))

private theorem fuel_bound {w f j v : ℕ} {s : Machine}
    (h : run w code f s = some (v,j)) : j ≤ f := by
  induction f generalizing s j with
  | zero => simp [run] at h
  | succ f ih =>
    rw [run] at h
    cases hs : step w code s with
    | fault => simp [hs] at h
    | halt a => simp [hs] at h; omega
    | next t =>
      rw [hs] at h
      cases hr : run w code f t with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a,i⟩ := p
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        exact Nat.succ_le_succ (ih hr)

theorem first_halt (es : List (Fin n × Fin n)) (k : ℕ) :
    let s := State.init (r := 13) (input es k)
    let (ans,t) := solve es k
    run (width n es.length) code t s = some (ans.isSome.toNat,t) ∧
      ∀ j < t, run (width n es.length) code j s = none := by
  obtain ⟨_,_,_,hx,_⟩ := solve_spec es k
  refine ⟨hx.run_eq,fun j hj => ?_⟩
  cases h : run (width n es.length) code j (State.init (input es k)) with
  | none => rfl
  | some p =>
    obtain ⟨v,i⟩ := p
    have he := (hx.unique (Executes.of_run h)).2
    exact (hj.not_ge (he.trans_le (fuel_bound h))).elim

theorem accepted (es : List (Fin n × Fin n)) (k : ℕ) (f : Vector ℕ n)
    (he : (solve es k).1 = some f) : Accepted es k f := by
  obtain ⟨hg,hs,hk,_,_⟩ := (solve_spec es k).1.1 _ he
  rw [deletions_get] at hk
  exact (accepted_iff _ _ _).mpr ⟨hs,hk,hg⟩

def score (f : Vector ℕ n) := (deletions f.get).card

/-- Both programs fail on exactly the same inputs. On success their
cardinalities agree even when the programs select different sets. -/
theorem agrees (es : List (Fin n × Fin n)) (k : ℕ) :
    (solve es k).1.map score = (Indexed.Packed.capped n es k).1.map score := by
  have h : correct es k (solve es k).1 := (solve_spec es k).1
  have p := (Indexed.Packed.capped_spec n es k).1
  generalize solve es k = s at h ⊢
  generalize Indexed.Packed.capped n es k = z at p ⊢
  obtain ⟨⟨hy,hn⟩,hm⟩ := p
  cases hs : s.1 with
  | none =>
    cases hz : z.1 with
    | none => rfl
    | some y =>
      have hp := hy (Indexed.read (Indexed.Certificate.mask y)) (by simp [hz])
      exact (h.2 hs _ hp.1 hp.2).elim
  | some x =>
    obtain ⟨_,_,hk,hf,hmin⟩ := h.1 x hs
    cases hz : z.1 with
    | none => exact (hn (by simp [hz]) _ hk hf).elim
    | some y =>
      have he : z.1.map (Indexed.read ∘ Indexed.Certificate.mask) =
          some (Indexed.read (Indexed.Certificate.mask y)) := by simp [hz]
      have hp := hy _ he
      simp only [Option.map_some, Option.some.injEq,score,deletions_get y]
      exact Nat.le_antisymm (hmin _ hp.2) (hm _ he _ hf)

/-- The number of leaves controls the cost even when all searches fail. -/
theorem binomial (es : List (Fin n × Fin n)) (k : ℕ) :
    let m := es.length
    let q := min k n
    (solve es k).2 ≤ 4*n+9 +
      ((work n m+6*n+3+15*n)*(∑ j ∈ Finset.range (q+1), n.choose j)+5)*(q+1)+1 := by
  have ht := (solve_spec es k).2.1
  rw [beforeHalt,phase,treeTime,leaves_eq] at ht
  exact ht

private theorem coarse (n m k : ℕ) :
    cost n m k ≤ 2^n * (128*(n+1)^3) * (n+m+1) := by
  let a := work n m+6*n+3+15*n
  have hl : (a*min (2^n) ((n+1)^min k n)+5)*(min k n+1) ≤
      (a*2^n+5)*(n+1) :=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left a (min_le_left _ _)) _)
      (Nat.succ_le_succ (min_le_right _ _))
  have hu : cost n m k ≤ (4*n+10 + (a+5)*(n+1))*2^n := by
    change 4*n+9 + (a*min (2^n) ((n+1)^min k n)+5)*(min k n+1)+1 ≤ _
    have hp : 1 ≤ 2^n := Nat.two_pow_pos _
    have hb := Nat.le_mul_of_pos_right (4*n+10+5*(n+1)) hp
    have he : (4*n+10+(a+5)*(n+1))*2^n =
        (4*n+10+5*(n+1))*2^n + (a*2^n)*(n+1) := by ring
    rw [he,Nat.add_mul (a*2^n)] at *
    omega
  refine hu.trans ?_
  rw [Nat.mul_comm _ (2^n),Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  unfold a work
  ring_nf
  omega

/-- In this range the complete instruction bound is at most the indexed
deadline. Outside it we use the binomial estimate, without claiming the
same parameter dependence as in the indexed algorithm. -/
theorem within_deadline (es : List (Fin n × Fin n)) (k : ℕ)
    (hn : n ≤ k*logStar k+232*(k+1)) :
    (solve es k).2 ≤ Indexed.bound n es.length k := by
  have hlen : n+1 ≤ 256*(k+1)^2 := by
    have h := Nat.mul_le_mul_left k (logStar_le_self k)
    nlinarith
  have hp : n+1 ≤ 2^(8+2*k) := by
    rw [pow_add, Nat.mul_comm 2 k,pow_mul]
    exact hlen.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self _))
  have hc : 128*(n+1)^3 ≤ 2^(7+(8+2*k)*3) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
  refine ((solve_spec es k).2.2.1.trans (coarse _ _ _)).trans ?_
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Read the answer directly from *any* halting configuration. In particular,
no second search is used to choose the witness returned by the interpreter. -/
theorem read_halt (es : List (Fin n × Fin n)) (k : ℕ) {z : Machine} {i v : ℕ}
    (h : Runs (width n es.length) code (State.init (input es k)) z i)
    (hs : step (width n es.length) code z = .halt v) :
    solve es k = (output n z v,i+1) ∧ v = (solve es k).1.isSome.toNat ∧
      ∀ f, (solve es k).1 = some f → ∀ u : Fin n, z.data.mem (u.val+3) = f.get u := by
  obtain ⟨_,_,hp,hx,_⟩ := solve_spec es k
  have hv := (Executes.of_runs h (Executes.halt hs)).unique hx
  have ht : i+1 ≤ cost n es.length k := hv.2.trans_le hp
  have he : solve es k = (output n z v,i+1) := drive_halt h hs ht
  refine ⟨he,hv.1,?_⟩
  intro f hf u
  have ho : v = (solve es k).1.isSome.toNat := hv.1
  rw [hf] at ho
  change v = 1 at ho
  rw [he] at hf
  simp [output,ho] at hf
  subst f
  simp [Vector.get]
  rfl

/-- A run on the bare input reaches the indicated table, with the halt
itself contributing the last instruction. -/
theorem halt_table (es : List (Fin n × Fin n)) (k : ℕ) :
    let s := State.init (r := 13) (input es k)
    let w := width n es.length
    let (ans,t) := solve es k
    ∃ z i, Runs w code s z i ∧ step w code z = .halt ans.isSome.toNat ∧
      t = i+1 ∧ z.data.Bounded w ∧
      ∀ f, ans = some f → ∀ u : Fin n, z.data.mem (u.val+3) = f.get u := by
  obtain ⟨z,i,h,hs,ht⟩ := (solve_spec es k).2.2.2.1
  exact ⟨z,i,h,hs,ht,bounded h,(read_halt es k h hs).2.2⟩

end DFVS.Flat.Search
