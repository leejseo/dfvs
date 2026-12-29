import DFVS.RamPacked
import CslibFrontier.Computability.WordRAM.ListArray

/-!
# A fixed Word-RAM verifier for directed feedback vertex sets

The input contains two header words, a certificate and the raw arc list.
Endpoint words address the corresponding entries of the certificate.
The program reads no other data. Its cost counts instructions, including
the final halt, in the standard basis of CSLib Frontier.
-/

namespace DFVS.Flat

open Cslib.WordRAM
open Indexed.Certificate

/-- Registers are zero, one, end of input, cursor, two temporaries,
end of certificate, and remaining budget, in that order. -/
def program : Program .standard 8 := [
  .op (.const 1 1), .op (.load 2 0), .op (.load 6 1),
  .op (.const 3 2), .op (.load 7 3),
  -- 5. Count deletions.
  .branch (.eq 3 6) 12, .op (.bin .add 3 3 1), .op (.load 4 3),
  .branch (.lt 0 4) 5, .branch (.eq 7 0) 22, .op (.bin .sub 7 7 1), .jump 5,
  -- 12. Check one arc, following two pointers into the certificate.
  .branch (.eq 3 2) 23,
  .op (.bin .add 3 3 1), .op (.load 4 3), .op (.load 4 4),
  .op (.bin .add 3 3 1), .op (.load 5 3), .op (.load 5 5),
  .branch (.eq 4 0) 12, .branch (.eq 5 0) 12, .branch (.lt 5 4) 12,
  .halt 0, .halt 1]

theorem program_length : program.length = 24 := rfl

theorem deterministic : program.IsRandFree ∧ ¬program.ReadsWidth := by
  simp [program, Program.IsRandFree, Instr.IsRandFree, Program.ReadsWidth, Instr.ReadsWidth,
    Op.ReadsWidth, Op.bin]

variable {n : ℕ}

def endpoints : List (Fin n × Fin n) → List ℕ
  | [] => []
  | (u,v) :: es => (u.val+3) :: (v.val+3) :: endpoints es

def encode (es : List (Fin n × Fin n)) (k : ℕ) (z : Vector ℕ n) :=
  (n+2) :: min k n :: (z.toList ++ endpoints es)

def width (n m : ℕ) := (n+m+1).log2 + 2

def cost (n m : ℕ) := 8 + 7*n + 10*m

theorem length_endpoints (es : List (Fin n × Fin n)) :
    (endpoints es).length = 2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [endpoints, ih, Nat.mul_add]

theorem length_encode (es : List (Fin n × Fin n)) (k : ℕ) (z : Vector ℕ n) :
    (encode es k z).length = n+2+2*es.length := by
  simp [encode, length_endpoints]; omega

theorem fits (es : List (Fin n × Fin n)) (k : ℕ) {z : Vector ℕ n}
    (hz : ∀ v, z.get v ≤ 2*n+2) : InputFits (width n es.length) (encode es k z) := by
  have h : Fits (width n es.length) (2*(n+es.length+1)) := by
    unfold Fits width
    rw [Nat.pow_succ]
    have hlog : n+es.length+1 < 2^((n+es.length+1).log2+1) :=
      (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    omega
  have small : ∀ a ∈ endpoints es, a ≤ n+2 := by
    clear h
    induction es with
    | nil => simp [endpoints]
    | cons e es ih =>
      simp only [endpoints, List.mem_cons]
      rintro a (rfl|rfl|ha) <;> first | exact ih _ ha | omega
  constructor
  · rw [length_encode]; exact h.of_le (by omega)
  · intro a ha
    simp only [encode, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | rfl | ha | ha
    · exact h.of_le (by omega)
    · exact h.of_le (by omega)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      have hi' : i < n := by simpa using hi
      exact h.of_le (by simpa [Vector.get] using (hz ⟨i,hi'⟩).trans (show 2*n+2 ≤ 2*(n+es.length+1) by omega))
    · exact h.of_le ((small _ ha).trans (by omega))

/-- A segment immediately after address i. -/
def Segment (M : ℕ → ℕ) (i : ℕ) (xs : List ℕ) : Prop :=
  Block.HoldsList (i+1) xs M

variable {M : ℕ → ℕ} {i a b j k w t e l pc : ℕ} {xs ys : List ℕ}

theorem Segment.cons (h : Segment M i (a :: xs)) :
    M (i+1) = a ∧ Segment M (i+1) xs :=
  Block.holdsList_cons_iff.mp h

theorem Segment.append (h : Segment M i (xs ++ ys)) :
    Segment M i xs ∧ Segment M (i+xs.length) ys := by
  obtain ⟨hx,hy⟩ := Block.holdsList_append_iff.mp h
  rw [show i+1+xs.length = i+xs.length+1 by omega] at hy
  exact ⟨hx,hy⟩

theorem Segment.init (input : List ℕ) : Segment (Data.init (r := 8) input).mem 0 input := by
  intro j
  change (Data.init (r := 8) input).mem (0+1+j.val) = input[j.val]
  rw [Nat.add_comm 1 j.val, Data.init_mem_succ]
  simp [List.getD]

/-- The verifier halts by the given deadline and returns the truth value of P. -/
def Checks (w pc : ℕ) (x : Data 8) (P : Prop) (t : ℕ) : Prop :=
  ∃ v d, Executes w program ⟨pc,x⟩ v d ∧ d ≤ t ∧ v ≤ 1 ∧ (v = 1 ↔ P)

variable {x y : Data 8} {P Q : Prop}

theorem Checks.weaken {t' : ℕ} (h : Checks w pc x P t) (ht : t ≤ t') (hq : P ↔ Q) :
    Checks w pc x Q t' := by
  obtain ⟨v,d,he,hd,hv,hp⟩ := h
  exact ⟨v,d,he,hd.trans ht,hv,hp.trans hq⟩

theorem Checks.head (h : Next w program ⟨pc,x⟩ ⟨j,y⟩) (r : Checks w j y P t) :
    Checks w pc x P (t+1) := by
  obtain ⟨v,d,he,hd,hv,hp⟩ := r
  exact ⟨v,d+1,he.head h,Nat.succ_le_succ hd,hv,hp⟩

theorem op {o : Op .standard 8} (hp : program[pc]? = some (.op o))
    (he : o.eval w x = some y) (r : Checks w (pc+1) y P t) : Checks w pc x P (t+1) :=
  Checks.head (step_op (s := ⟨pc,x⟩) hp he) r

theorem yes {c : Cond 8} (hp : program[pc]? = some (.branch c j)) (hc : c.Holds x)
    (r : Checks w j x P t) : Checks w pc x P (t+1) := by
  refine Checks.head ?_ r
  unfold Next
  rw [step_branch (s := ⟨pc,x⟩) hp, if_pos hc]

theorem no {c : Cond 8} (hp : program[pc]? = some (.branch c j)) (hc : ¬c.Holds x)
    (r : Checks w (pc+1) x P t) : Checks w pc x P (t+1) := by
  refine Checks.head ?_ r
  unfold Next
  rw [step_branch (s := ⟨pc,x⟩) hp, if_neg hc]

def regs (M : ℕ → ℕ) (o e i a b l k : ℕ) : Data 8 :=
  ⟨![0,o,e,i,a,b,l,k],M⟩

theorem set1 (M : ℕ → ℕ) (o e i a b l k v : ℕ) :
    (regs M o e i a b l k).set 1 v = regs M v e i a b l k := by
  apply Data.ext
  · funext ⟨u,hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _+8 => omega
  · rfl

theorem set2 (M : ℕ → ℕ) (o e i a b l k v : ℕ) :
    (regs M o e i a b l k).set 2 v = regs M o v i a b l k := by
  apply Data.ext
  · funext ⟨u,hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _+8 => omega
  · rfl

theorem set3 (M : ℕ → ℕ) (o e i a b l k v : ℕ) :
    (regs M o e i a b l k).set 3 v = regs M o e v a b l k := by
  apply Data.ext
  · funext ⟨u,hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _+8 => omega
  · rfl

theorem set4 (M : ℕ → ℕ) (o e i a b l k v : ℕ) :
    (regs M o e i a b l k).set 4 v = regs M o e i v b l k := by
  apply Data.ext
  · funext ⟨u,hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _+8 => omega
  · rfl

theorem set5 (M : ℕ → ℕ) (o e i a b l k v : ℕ) :
    (regs M o e i a b l k).set 5 v = regs M o e i a v l k := by
  apply Data.ext
  · funext ⟨u,hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _+8 => omega
  · rfl

theorem set6 (M : ℕ → ℕ) (o e i a b l k v : ℕ) :
    (regs M o e i a b l k).set 6 v = regs M o e i a b v k := by
  apply Data.ext
  · funext ⟨u,hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _+8 => omega
  · rfl

theorem set7 (M : ℕ → ℕ) (o e i a b l k v : ℕ) :
    (regs M o e i a b l k).set 7 v = regs M o e i a b l v := by
  apply Data.ext
  · funext ⟨u,hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _+8 => omega
  · rfl

theorem inc (hp : program[pc]? = some (.op (.bin .add 3 3 1))) (hi : Fits w (i+1))
    (r : Checks w (pc+1) (regs M 1 e (i+1) a b l k) P t) :
    Checks w pc (regs M 1 e i a b l k) P (t+1) := by
  refine op hp ?_ r
  change Data.put w (regs M 1 e i a b l k) 3 (i+1) = _
  rw [Data.put_of_fits hi, set3]

theorem load4 {u : Fin 8} {v : ℕ} (hp : program[pc]? = some (.op (.load 4 u)))
    (hv : M ((regs M 1 e i a b l k).regs u) = v)
    (r : Checks w (pc+1) (regs M 1 e i v b l k) P t) :
    Checks w pc (regs M 1 e i a b l k) P (t+1) := by
  refine op hp ?_ r
  rw [Op.eval_load, set4]
  rw [← hv]
  rfl

theorem load5 {u : Fin 8} {v : ℕ} (hp : program[pc]? = some (.op (.load 5 u)))
    (hv : M ((regs M 1 e i a b l k).regs u) = v)
    (r : Checks w (pc+1) (regs M 1 e i a v l k) P t) :
    Checks w pc (regs M 1 e i a b l k) P (t+1) := by
  refine op hp ?_ r
  rw [Op.eval_load, set5]
  rw [← hv]
  rfl

theorem reject (h : ¬P) (hpos : 1 ≤ t) : Checks w 22 (regs M 1 e i a b l k) P t := by
  exact ⟨0,1,Executes.halt (step_halt (i := 0) rfl),hpos,by decide,by simp [h]⟩

theorem accept (h : P) (hpos : 1 ≤ t) : Checks w 23 (regs M 1 e i a b l k) P t := by
  exact ⟨1,1,Executes.halt (step_halt (i := 1) rfl),hpos,by decide,by simp [h]⟩

theorem good_cons (es : List (Fin n × Fin n)) (z : Vector ℕ n) (u v : Fin n) :
    Good ((u,v)::es) z ↔ (z.get u = 0 ∨ z.get v = 0 ∨ z.get v < z.get u) ∧ Good es z := by
  constructor
  · intro h
    exact ⟨h u v (by simp), h.transfer fun _ _ hm => List.mem_cons_of_mem _ hm⟩
  · rintro ⟨ht, hr⟩ x y hm
    rcases List.mem_cons.mp hm with he | he
    · cases he; exact ht
    · exact hr x y he

theorem edges (es : List (Fin n × Fin n)) (z : Vector ℕ n)
    (table : ∀ u, M (u.val+3) = z.get u)
    (hi : e = i+2*es.length) (hf : Fits w e) (hs : Segment M i (endpoints es)) :
    Checks w 12 (regs M 1 e i a b l k) (Good es z) (10*es.length+2) := by
  induction es generalizing i a b with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hi ⊢
    refine yes (c := .eq 3 2) (j := 23) rfl hi.symm ?_
    exact accept (by simp [Good]) le_rfl
  | cons f es ih =>
    rcases f with ⟨u,v⟩
    rw [List.length_cons, Nat.mul_succ] at hi ⊢
    have hlt : i < e := by omega
    obtain ⟨hu,hs⟩ := hs.cons
    obtain ⟨hv,hs⟩ := hs.cons
    have rest := ih (i := i+1+1) (a := z.get u) (b := z.get v) (by omega) hs
    have pass (h : z.get u = 0 ∨ z.get v = 0 ∨ z.get v < z.get u) :
        Good es z ↔ Good ((u,v)::es) z := by rw [good_cons, and_iff_right h]
    refine no (c := .eq 3 2) (j := 23) rfl hlt.ne ?_
    refine inc rfl (hf.of_le (by omega)) ?_
    refine load4 (u := 3) rfl hu ?_
    refine load4 (u := 4) rfl (table u) ?_
    refine inc rfl (hf.of_le (by omega)) ?_
    refine load5 (u := 3) rfl hv ?_
    refine load5 (u := 5) rfl (table v) ?_
    by_cases h : z.get u = 0
    · refine yes (c := .eq 4 0) (j := 12) rfl h ?_
      exact rest.weaken (by omega) (pass (.inl h))
    refine no (c := .eq 4 0) (j := 12) rfl h ?_
    by_cases g : z.get v = 0
    · refine yes (c := .eq 5 0) (j := 12) rfl g ?_
      exact rest.weaken (by omega) (pass (.inr (.inl g)))
    refine no (c := .eq 5 0) (j := 12) rfl g ?_
    by_cases s : z.get v < z.get u
    · refine yes (c := .lt 5 4) (j := 12) rfl s ?_
      exact rest.weaken (by omega) (pass (.inr (.inr s)))
    refine no (c := .lt 5 4) (j := 12) rfl s ?_
    exact reject (by simp [good_cons,h,g,s]) (by omega)

theorem ranks (es : List (Fin n × Fin n)) (z : Vector ℕ n)
    (table : ∀ u, M (u.val+3) = z.get u)
    (hi : l = i+xs.length) (he : e = l+2*es.length) (hf : Fits w e)
    (hk : Fits w k) (hs : Segment M i xs) (ha : Segment M l (endpoints es)) :
    Checks w 5 (regs M 1 e i a b l k) (xs.count 0 ≤ k ∧ Good es z)
      (10*es.length+3+7*xs.length) := by
  induction xs generalizing i a k with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, Nat.mul_zero] at hi ⊢
    subst i
    refine yes (c := .eq 3 6) (j := 12) rfl rfl ?_
    exact (edges es z table he hf ha).weaken le_rfl (by simp)
  | cons v xs ih =>
    rw [List.length_cons] at hi
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc]
    have hlt : i < l := by omega
    obtain ⟨hv,hs⟩ := hs.cons
    refine no (c := .eq 3 6) (j := 12) rfl hlt.ne ?_
    refine inc rfl (hf.of_le (by omega)) ?_
    refine load4 (u := 3) rfl hv ?_
    by_cases h : 0 < v
    · refine yes (c := .lt 0 4) (j := 5) rfl h ?_
      refine (ih (i := i+1) (a := v) (by omega) hk hs).weaken (by omega) ?_
      simp [h.ne']
    refine no (c := .lt 0 4) (j := 5) rfl h ?_
    have hv0 : v = 0 := by omega
    by_cases g : k = 0
    · refine yes (c := .eq 7 0) (j := 22) rfl g ?_
      exact reject (by simp [hv0,g]) (by omega)
    refine no (c := .eq 7 0) (j := 22) rfl g ?_
    have hd := hk.of_le (show k-1 ≤ k by omega)
    refine op (o := .bin .sub 7 7 1) (y := regs M 1 e (i+1) v b l (k-1)) rfl ?_ ?_
    · change Data.put w (regs M 1 e (i+1) v b l k) 7 (k-1) = _
      rw [Data.put_of_fits hd, set7]
    refine Checks.head (j := 5) (y := regs M 1 e (i+1) v b l (k-1)) ?_ ?_
    · exact step_jump (t := 5) rfl
    refine (ih (i := i+1) (a := v) (by omega) hd hs).weaken le_rfl ?_
    simp only [hv0,List.count_cons_self]
    exact and_congr (by omega) Iff.rfl

theorem count (z : Vector ℕ n) :
    z.toList.count 0 = (Indexed.read (mask z)).card := by
  have ht : z.toList = (List.finRange n).map z.get := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      simp [Vector.get]
  rw [ht, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  congr 1

theorem header (he : M 0 = e) (hl : M 1 = l) (hk : M 2 = k) (hf : Fits w 2)
    (r : Checks w 5 (regs M 1 e 2 0 0 l k) P t) :
    Checks w 0 (regs M 0 0 0 0 0 0 0) P (t+5) := by
  refine op (o := .const 1 1) (y := regs M 1 0 0 0 0 0 0) rfl ?_ ?_
  · rw [Op.eval_const, Data.put_of_fits (hf.of_le (show 1 ≤ 2 by decide)), set1]
  refine op (o := .load 2 0) (y := regs M 1 e 0 0 0 0 0) rfl ?_ ?_
  · rw [Op.eval_load, set2, ← he]; rfl
  refine op (o := .load 6 1) (y := regs M 1 e 0 0 0 l 0) rfl ?_ ?_
  · rw [Op.eval_load, set6, ← hl]; rfl
  refine op (o := .const 3 2) (y := regs M 1 e 2 0 0 l 0) rfl ?_ ?_
  · rw [Op.eval_const, Data.put_of_fits hf, set3]
  refine op (o := .load 7 3) rfl ?_ r
  rw [Op.eval_load, set7, ← hk]; rfl

theorem init_regs (input : List ℕ) :
    Data.init input = regs (Data.init (r := 8) input).mem 0 0 0 0 0 0 0 := by
  apply Data.ext
  · funext ⟨u,hu⟩
    match u with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _+8 => omega
  · rfl

/-- The two loops use at most seven instructions per vertex and ten per arc.
The other eight instructions include the two loop exits and the halt. -/
theorem verify (es : List (Fin n × Fin n)) (k : ℕ) (z : Vector ℕ n)
    (hf : InputFits w (encode es k z)) :
    Checks w 0 (Data.init (encode es k z))
      ((Indexed.read (mask z)).card ≤ k ∧ Good es z) (cost n es.length) := by
  let M := (Data.init (r := 8) (encode es k z)).mem
  have he : M 0 = n+2+2*es.length := length_encode es k z
  have h0 := hf.1
  rw [length_encode] at h0
  have hs : Segment M 0 ((n+2) :: min k n :: (z.toList ++ endpoints es)) :=
    Segment.init (encode es k z)
  obtain ⟨hl,hk,hs⟩ := hs.cons.imp_right Segment.cons
  obtain ⟨hr,ha⟩ := hs.append
  have ha' : Segment M (n+2) (endpoints es) := by
    rwa [show 0+1+1+z.toList.length = n+2 by simp; omega] at ha
  have table : ∀ u : Fin n, M (u.val+3) = z.get u := by
    intro u
    rw [show u.val+3 = 0+1+1+1+u.val by omega, Block.HoldsList.get hr _ (by simp)]
    simp [Vector.get]
  have hrun := ranks (i := 2) (a := 0) (b := 0) (k := min k n) es z table
    (by simp; omega) rfl h0 (h0.of_le (by omega)) hr ha'
  rw [init_regs]
  refine (header he hl hk (h0.of_le (by omega)) hrun).weaken ?_ ?_
  · simp [cost]; omega
  · have hn : z.toList.count 0 ≤ n := by simpa using
      (List.count_le_length (a := 0) (l := z.toList))
    rw [← count]
    exact and_congr (by omega) Iff.rfl

/-- The result and exact instruction count, with enough fuel for either result. -/
def check (es : List (Fin n × Fin n)) (k : ℕ) (z : Vector ℕ n) :=
  run (width n es.length) program (cost n es.length) (.init (encode es k z))

theorem run_spec (es : List (Fin n × Fin n)) (k : ℕ) {z : Vector ℕ n}
    (hz : ∀ u, z.get u ≤ 2*n+2) :
    ∃ v t, check es k z = some (v,t) ∧ t ≤ cost n es.length ∧ v ≤ 1 ∧
      (v = 1 ↔ (Indexed.read (mask z)).card ≤ k ∧ Good es z) := by
  obtain ⟨v,t,he,ht,hv,hh⟩ := verify es k z (fits es k hz)
  exact ⟨v,t,run_mono he.run_eq ht,ht,hv,hh⟩

theorem bounded (es : List (Fin n × Fin n)) (k : ℕ) {z : Vector ℕ n}
    (hz : ∀ u, z.get u ≤ 2*n+2) {s : State 8}
    (h : Runs (width n es.length) program (.init (encode es k z)) s t) :
    s.data.Bounded (width n es.length) :=
  h.bounded_init (fits es k hz)

/-- A certificate has to fit the input format. The machine itself checks
the budget and the local tests on arcs. -/
def Accepted (es : List (Fin n × Fin n)) (k : ℕ) (z : Vector ℕ n) :=
  (∀ u, z.get u ≤ 2*n+2) ∧ ∃ t ≤ cost n es.length, check es k z = some (1,t)

theorem accepted_iff (es : List (Fin n × Fin n)) (k : ℕ) (z : Vector ℕ n) :
    Accepted es k z ↔ (∀ u, z.get u ≤ 2*n+2) ∧
      (Indexed.read (mask z)).card ≤ k ∧ Good es z := by
  constructor
  · rintro ⟨hz,t,_,h⟩
    obtain ⟨v,d,he,_,_,hv⟩ := run_spec es k hz
    rw [he] at h
    exact ⟨hz,hv.mp (congrArg Prod.fst (Option.some.inj h))⟩
  · rintro ⟨hz,hk,hg⟩
    obtain ⟨v,d,he,ht,_,hv⟩ := run_spec es k hz
    rw [hv.mpr ⟨hk,hg⟩] at he
    exact ⟨hz,d,ht,he⟩

/-- Every feasible set, including any choice among tied minima, admits
an accepted certificate. The set can be recovered from the zero entries. -/
theorem feasible_iff (es : List (Fin n × Fin n)) (k : ℕ) (X : Finset (Fin n)) :
    X.card ≤ k ∧ FVS (Indexed.relation n es) X ↔
      ∃ z, Accepted es k z ∧ Indexed.read (mask z) = X := by
  constructor
  · rintro ⟨hk,hx⟩
    let d := (Indexed.Buckets.load n es).val
    have hd : d.Valid := Indexed.Buckets.load_valid n es
    have hr : d.rel = Indexed.relation n es := Indexed.Buckets.load_rel n es
    let z := (build d (Indexed.bits X)).val
    have hm : Indexed.read (mask z) = X := by rw [show mask z = _ from mask_build d _, Indexed.read_bits]
    refine ⟨z,(accepted_iff es k z).mpr ⟨small hd _,hm.symm ▸ hk,?_⟩,hm⟩
    have hg : Good d.es z := good hd (by rw [Indexed.read_bits,hr]; exact hx)
    apply hg.transfer
    intro u v huv
    change d.rel u v
    rw [hr]
    exact huv
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨_,hk,hg⟩ := (accepted_iff _ _ _).mp hz
    exact ⟨hk,sound hg⟩

/-- Link both outcomes of the executable solver to the independent verifier. -/
theorem solver (es : List (Fin n × Fin n)) (k : ℕ) :
    let ans := (Indexed.Packed.solve n es k).1
    (∀ z, ans = some z → Accepted es k z ∧
      ∀ y, Accepted es k y → (Indexed.read (mask z)).card ≤ (Indexed.read (mask y)).card) ∧
    (ans = none ↔ ¬ ∃ z, Accepted es k z) := by
  dsimp only
  have hp := Indexed.Packed.solve_spec n es k
  generalize (Indexed.Packed.solve n es k) = result at hp ⊢
  obtain ⟨⟨⟨hy,hn⟩,hm⟩,_,hgood⟩ := hp
  have yesCase : ∀ z, result.1 = some z → Accepted es k z := by
    intro z hz
    obtain ⟨hg,hs⟩ := hgood z hz
    exact (accepted_iff _ _ _).mpr ⟨hs,(hy (Indexed.read (mask z)) (congrArg (Option.map (Indexed.read ∘ mask)) hz)).1,hg⟩
  refine ⟨fun z hz => ⟨yesCase z hz,fun y h => ?_⟩,fun h => ?_,fun h => ?_⟩
  · exact hm (Indexed.read (mask z)) (congrArg (Option.map (Indexed.read ∘ mask)) hz) _
      (sound ((accepted_iff _ _ _).mp h).2.2)
  · rintro ⟨z,hz⟩
    obtain ⟨_,hk,hg⟩ := (accepted_iff _ _ _).mp hz
    exact hn (by simp [h]) _ hk (sound hg)
  · cases he : result.1 with
    | none => rfl
    | some z => exact (h ⟨z,yesCase z he⟩).elim

/-- Search and verification may both clip the budget before initialization. -/
theorem capped_solver (es : List (Fin n × Fin n)) (k : ℕ) :
    let ans := (Indexed.Packed.capped n es k).1
    (∀ z, ans = some z → Accepted es k z ∧
      ∀ y, Accepted es k y → (Indexed.read (mask z)).card ≤ (Indexed.read (mask y)).card) ∧
    (ans = none ↔ ¬ ∃ z, Accepted es k z) := by
  have he : Accepted es (min k n) = Accepted es k := by
    funext z
    simp only [Accepted,check,encode,min_assoc,min_self]
  have h := solver es (min k n)
  rw [he] at h
  exact h

end DFVS.Flat
