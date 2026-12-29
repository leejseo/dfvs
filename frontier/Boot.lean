import Search

/-!
# Initializing the search and restoring a rejected mask

Both loops traverse the same vertex cells. The first writes a one to every
cell. The second leaves zeros untouched and decreases positive ranks to one.
No assumption on the incoming ranks is needed for the restoration.
-/
namespace DFVS.Flat.Search
open Cslib.WordRAM Indexed.Relax

variable {n w k d r i a b u : ℕ} {M : Memory}
  {es : List (Fin n × Fin n)} {c : Fin n → ℕ}

/-- Raw endpoint words follow a blank vertex table and two header cells. -/
def input (es : List (Fin n × Fin n)) (k : ℕ) :=
  Flat.encode es k (Vector.replicate n 0)

theorem bounds (n m : ℕ) : Bounds (Flat.width n m) n m := by
  have h : Fits (Flat.width n m) (2*(n+m+1)) := by
    unfold Fits Flat.width
    rw [Nat.pow_succ]
    have hlog : n+m+1 < 2^((n+m+1).log2+1) :=
      (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    omega
  exact ⟨h.of_le (by omega),h.of_le (by omega)⟩

theorem input_fits (es : List (Fin n × Fin n)) (k : ℕ) :
    InputFits (Flat.width n es.length) (input es k) := by
  apply Flat.fits
  simp [Vector.get]

/-- The header also computes the ceiling in register 10. -/
private theorem start {s : ℕ} {P : Post} {m : ℕ}
    (hw : Bounds w n m) (he : M 0 = n+2+2*m) (hl : M 1 = n+2) (hk : M 2 = k)
    (hr : To w 8 (bank M n m k 0 0 2 0 0 0) P s) :
    To w 0 (regs M 0 0 0 0 0 0 0 0 0 0 0 0) P (s+8) := by
  let e := n+2+2*m
  have hf : Fits w 2 := hw.last.of_le (by omega)
  refine op (o := .const 1 1) (y := regs M 1 0 0 0 0 0 0 0 0 0 0 0) rfl ?_ ?_
  · rw [Op.eval_const, Data.put_of_fits (hf.of_le (show 1 ≤ 2 by decide))]
    apply congrArg some
    matchRegs
  refine op (o := .load 2 0) (y := regs M 1 e 0 0 0 0 0 0 0 0 0 0) rfl ?_ ?_
  · rw [Op.eval_load, show e = M 0 from he.symm]
    apply congrArg some
    matchRegs
  refine op (o := .load 6 1) (y := regs M 1 e 0 0 0 (n+2) 0 0 0 0 0 0) rfl ?_ ?_
  · rw [Op.eval_load, ← hl]
    apply congrArg some
    matchRegs
  refine op (o := .const 12 2) (y := regs M 1 e 0 0 0 (n+2) 0 0 0 0 0 2) rfl ?_ ?_
  · rw [Op.eval_const, Data.put_of_fits hf]
    apply congrArg some
    matchRegs
  refine op (o := .load 7 12) (y := regs M 1 e 0 0 0 (n+2) k 0 0 0 0 2) rfl ?_ ?_
  · rw [Op.eval_load, ← hk]
    apply congrArg some
    matchRegs
  refine op (o := .bin .sub 10 6 12) (y := regs M 1 e 0 0 0 (n+2) k 0 0 n 0 2) rfl ?_ ?_
  · change Data.put w (regs M 1 e 0 0 0 (n+2) k 0 0 0 0 2) 10 (n+2-2) = _
    rw [Nat.add_sub_cancel, Data.put_of_fits (hw.ceiling.of_le (show n ≤ 2*n+2 by omega))]
    apply congrArg some
    matchRegs
  refine op (o := .bin .add 10 10 6) (y := bank M n m k 0 0 0 0 0 0) rfl ?_ ?_
  · change Data.put w (regs M 1 e 0 0 0 (n+2) k 0 0 n 0 2) 10 (n+(n+2)) = _
    rw [show n+(n+2) = 2*n+2 by omega, Data.put_of_fits hw.ceiling]
    apply congrArg some
    matchRegs
  exact first rfl hr

private theorem init_regs (xs : List ℕ) :
    Data.init xs = regs (Data.init (r := 13) xs).mem 0 0 0 0 0 0 0 0 0 0 0 0 := by
  matchRegs

/-- The first i cells are ones. Each remaining cell costs four steps. -/
private theorem fill (hw : Bounds w n es.length) (hm : Layout M es c)
    (i t : ℕ) (hi : i+t = n) (hp : ∀ v, v.val < i → c v = 1) :
    To w 8 (bank M n es.length k 0 0 (i+2) 0 0 0) (Ready es k 0 0 ∅) (4*t+1) := by
  induction t generalizing i M c with
  | zero =>
    refine yes (c := .eq 3 6) (j := 12) rfl (show i+2 = n+2 by omega) ?_
    have he : c = labels ∅ := by
      funext v
      simpa [labels] using hp v (by omega)
    exact To.stop ⟨M,i+2,0,0,0,he ▸ hm,rfl⟩
  | succ t ih =>
    rw [show 4*(t+1)+1 = 4*t+1+1+1+1+1 by omega]
    refine no (c := .eq 3 6) (j := 12) rfl (show i+2 ≠ n+2 by omega) ?_
    refine inc rfl (hw.last.of_le (by omega)) ?_
    refine putOne rfl ?_
    refine jump (j := 8) rfl ?_
    let v : Fin n := ⟨i,by omega⟩
    refine ih (hm.set v 1) (i+1) (by omega) ?_
    intro j hj
    by_cases h : j = v
    · subst j; simp
    · rw [Function.update_of_ne h]
      exact hp j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun e => h (Fin.ext e)))

theorem boot (es : List (Fin n × Fin n)) (k : ℕ) :
    To (Flat.width n es.length) 0 (Data.init (input es k))
      (Ready es (min k n) 0 0 ∅) (4*n+9) := by
  let M := (Data.init (r := 13) (input es k)).mem
  let z := Vector.replicate n (0 : ℕ)
  have he : M 0 = n+2+2*es.length := Flat.length_encode es k z
  have hs : Segment M 0 ((n+2) :: min k n :: (z.toList ++ endpoints es)) :=
    Segment.init (input es k)
  obtain ⟨hl,hk,hs⟩ := hs.cons.imp_right Segment.cons
  have ha : Segment M (n+2) (endpoints es) := by
    have h := hs.append.2
    rwa [show 0+1+1+z.toList.length = n+2 by simp; omega] at h
  have hm : Layout M es (fun v => M (v.val+3)) := ⟨fun _ => rfl,ha⟩
  rw [init_regs]
  have hw := bounds n es.length
  exact start hw he hl hk (fill hw hm 0 n (by omega) (by simp))

/-- Exactly the first i ranks have been reset. -/
private def normalized (c : Fin n → ℕ) (i : ℕ) (v : Fin n) :=
  if v.val < i then labels (deletions c) v else c v

private theorem advance (c : Fin n → ℕ) (v : Fin n) :
    normalized c (v.val+1) =
      Function.update (normalized c v.val) v (labels (deletions c) v) := by
  funext j
  by_cases h : j = v
  · subst j; simp [normalized]
  · have hn : j.val ≠ v.val := fun e => h (Fin.ext e)
    rw [Function.update_of_ne h]
    simp only [normalized,show j.val < v.val+1 ↔ j.val < v.val by omega]

private theorem restoreRanks (hw : Bounds w n es.length)
    (i t : ℕ) (hi : i+t = n) (hm : Layout M es (normalized c i)) :
    To w 27 (bank M n es.length k d r (i+2) a b u)
      (Back es k d r 0 (deletions c)) (6*t+2) := by
  induction t generalizing i M a with
  | zero =>
    refine yes (c := .eq 3 6) (j := 33) rfl (show i+2 = n+2 by omega) ?_
    refine first rfl ?_
    have he : normalized c i = labels (deletions c) := by
      funext j
      exact if_pos (show j.val < i by omega)
    exact To.stop ⟨M,a,b,u,he ▸ hm,rfl⟩
  | succ t ih =>
    let v : Fin n := ⟨i,by omega⟩
    have he : normalized c i v = c v := if_neg (Nat.lt_irrefl _)
    rw [show 6*(t+1)+2 = 6*t+2+1+1+1+1+1+1 by omega]
    refine no (c := .eq 3 6) (j := 33) rfl (show i+2 ≠ n+2 by omega) ?_
    refine inc rfl (hw.last.of_le (by omega)) ?_
    refine loadA rfl ((hm.get v).trans he) ?_
    by_cases hz : c v = 0
    · refine yes (c := .eq 4 0) (j := 27) rfl hz ?_
      refine To.mono (s := 6*t+2) (by omega) (ih (i+1) (by omega) ?_)
      have hx : labels (deletions c) v = normalized c i v := by simp [labels,hz,he]
      change Layout M es (normalized c (v.val+1))
      rw [advance,hx,Function.update_eq_self]
      exact hm
    · refine no (c := .eq 4 0) (j := 27) rfl hz ?_
      refine putOne rfl ?_
      refine jump (j := 27) rfl ?_
      refine ih (i+1) (by omega) ?_
      have hx : labels (deletions c) v = 1 := by simp [labels,hz]
      change Layout (Function.update M (v.val+3) 1) es (normalized c (v.val+1))
      rw [advance,hx]
      exact hm.set v 1

/-- On the way back from a failed test, discard ranks but keep all decisions. -/
theorem reset {w k d r i a b u : ℕ} {M : Memory} {n : ℕ}
    {es : List (Fin n × Fin n)} {c : Fin n → ℕ}
    (hw : Bounds w n es.length) (hm : Layout M es c) :
    To w 26 (bank M n es.length k d r i a b u)
      (Back es k d r 0 (deletions c)) (6*n+3) := by
  refine first rfl (restoreRanks hw 0 n (by omega) ?_)
  exact hm

end DFVS.Flat.Search
