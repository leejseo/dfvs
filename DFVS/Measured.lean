import DFVS.Accounting

/-!
# Measuring disjoint calls throughout iterative compression

Each evaluated nontrivial intersection guess runs the metered algorithm
on its own residual graph, with its remaining terminals and budget. We
sum over all tickets, preserving the first successful answer. We compare
this scan accounting to the uniform charge used in the recursive proof.
The comparison covers the same short-circuiting behavior at every level.
-/

namespace DFVS.Compression
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : V → V → Prop} {W X : Finset V} {k a m : ℕ}

private def trial {α : Type*} (f : α → Run V) : List α → Run V
  | [] => ⟨none, 0⟩
  | a :: as =>
    let r := f a
    match r.out with
    | some _ => r
    | none =>
      let s := trial f as
      ⟨s.out, r.work + s.work⟩

private theorem compress_eq [LinearOrder V] (solve : Solver V) (G : V → V → Prop)
    (W : Finset V) (k t : ℕ) :
    compress solve G W k t = trial (branch solve G W k t) (guesses W) := by
  unfold compress
  generalize guesses W = L
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [trial, ← ih]
    rfl

private structure Tracks (k : ℕ) (x y : Run V) (reserve credit : ℕ) : Prop where
  out : x.out = y.out
  work : x.work + reserve ≤ y.work + credit
  budget : ∀ X, x.out = some X → X.card ≤ k

private theorem trial_tracks {α : Type*} {f g : α → Run V} {n : ℕ}
    (hf : ∀ i, Tracks k (f i) (g i) 0 n) (L : List α) :
    Tracks k (trial f L) (trial g L) 0 (L.length*n) := by
  induction L with
  | nil => exact ⟨rfl,Nat.zero_le _,fun _ h => by contradiction⟩
  | cons i L ih =>
    have h := hf i
    have hw := h.work
    have hi := ih.work
    cases e : (f i).out with
    | some X =>
      simp only [trial,← h.out,e,List.length_cons,Nat.succ_mul]
      exact ⟨h.out,by omega,h.budget⟩
    | none =>
      simp only [trial,← h.out,e,List.length_cons,Nat.succ_mul]
      exact ⟨ih.out,by dsimp; omega,ih.budget⟩

private theorem trial_head {α : Type*} {f g : α → Run V} {n z : ℕ} {i : α}
    (hf : ∀ j, Tracks k (f j) (g j) 0 n) (h : Tracks k (f i) (g i) z n) (L : List α) :
    Tracks k (trial f (i :: L)) (trial g (i :: L)) z ((i :: L).length*n) := by
  have ih := trial_tracks hf L
  have hw := h.work
  have hi := ih.work
  cases e : (f i).out with
  | some X =>
    simp only [trial,← h.out,e,List.length_cons,Nat.succ_mul]
    exact ⟨h.out,by omega,h.budget⟩
  | none =>
    simp only [trial,← h.out,e,List.length_cons,Nat.succ_mul]
    exact ⟨ih.out,by dsimp; omega,ih.budget⟩

variable [Fintype V]

theorem arcCount_remove_le (G : V → V → Prop) (I : Finset V) :
    arcCount (remove G I) ≤ arcCount G := by
  apply card_le_card
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.2.1⟩

section Calls
variable [DecidableEq V]

/-- Run every ticket in the same order, including all unsuccessful tickets.
The measured traversal produces the graph state used by the validity test. -/
def measuredCall (G : V → V → Prop) (W : Finset V) (b : ℕ) : Run V :=
  let n := Fintype.card V
  let m := arcCount G
  let xs := (univ : Finset (Branch W.card b)).toList.map
    (fun q => (q.1.execute G W n m q.2).1)
  ⟨(xs.find? fun x => decide (accept G W b x)).map Prod.fst,
    totalWork G W b n m⟩

theorem measuredCall_out (hW : W.Nonempty) (b : ℕ) :
    (measuredCall G W b).out = disjointSolver G W b := by
  have he : (fun q : Branch W.card b =>
      (q.1.execute G W (Fintype.card V) (arcCount G) q.2).1) = output G W b := by
    funext q
    exact (q.1.execute_spec _ _ _ _ _ (card_pos.mpr hW)).1
  simp only [measuredCall,disjointSolver,he]

theorem measuredCall_le (hW : W.Nonempty) (ha : 1 ≤ a) (b : ℕ) :
    (measuredCall G W b).work ≤ disjointTime a 34 W.card b (Fintype.card V) (arcCount G) :=
  totalWork_le G W b _ _ hW a ha

private theorem measuredCall_budget (G : V → V → Prop) (W : Finset V) (b : ℕ)
    (X : Finset V) (h : (measuredCall G W b).out = some X) : X.card ≤ b := by
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
  have hh := List.find?_some hx
  exact (of_decide_eq_true hh).2.1

/-- Slack in the exponent of totalWork_le pays for extra scans. -/
private theorem call_slack (hW : W.Nonempty) (ha : 1 ≤ a) (b : ℕ) :
    2 * (measuredCall G W b).work ≤ disjointTime a 34 W.card b
      (Fintype.card V) (arcCount G) := by
  let n := Fintype.card V
  let m := arcCount G
  have hc : Fintype.card (Branch W.card b) ≤ 2^(a*b*logStar W.card + 24*(W.card+b)) := by
    apply (branches_sharp _ _).trans
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ ha)) _)
  have hs : totalWork G W b n m ≤ Fintype.card (Branch W.card b) *
      (2^(2*W.card) * Profile.allowance W.card b n m) := by
    unfold totalWork
    apply (sum_le_card_nsmul _ _ _ (fun q _ =>
      (q.1.execute_spec G W n m q.2 (card_pos.mpr hW)).2)).trans
    rw [card_univ,nsmul_eq_mul,Nat.cast_id]
  refine (Nat.mul_le_mul_left 2 (hs.trans (Nat.mul_le_mul_right _ hc))).trans ?_
  unfold Profile.allowance disjointTime
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← pow_succ',← pow_add,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end Calls

section Search
variable [LinearOrder V]

omit [Fintype V] in
private theorem guesses_head (W : Finset V) : ∃ L, guesses W = ∅ :: L := by
  have aux (L : List V) : ∃ l, L.sublists = [] :: l := by
    induction L with
    | nil => exact ⟨[],rfl⟩
    | cons x xs ih =>
      obtain ⟨l,hl⟩ := ih
      rw [List.sublists_cons,hl]
      exact ⟨_,rfl⟩
  obtain ⟨l,hl⟩ := aux (W.sort (· ≤ ·))
  unfold guesses
  rw [hl]
  exact ⟨_,rfl⟩

/-- Each visited guess costs a scan, including guesses that exceed the
budget or remove every terminal. Disjoint calls use the reduced graph. -/
def measuredBranch (G : V → V → Prop) (W : Finset V) (k : ℕ) (I : Finset V) : Run V :=
  let n := Fintype.card V + arcCount G
  if I.card ≤ k then
    if W \ I = ∅ then ⟨some I,n⟩
    else
      let r := measuredCall (remove G I) (W \ I) (k-I.card)
      ⟨r.out.map (I ∪ ·), r.work + n⟩
  else ⟨none,n⟩

private def reserve (k n : ℕ) := (2^(k+1) + (3*k+10))*n

private theorem reserve_le (a k n m : ℕ) :
    2 * reserve k (n+m) ≤ charge a 34 n m k := by
  rw [reserve,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  have h : 2 * (2^(k+1) + (3*k+10)) ≤ 2^(k+5) := by
    rw [show k+5 = k+1+4 by omega,pow_add 2 (k+1) 4]
    have hx : k+1 ≤ 2^k := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem branch_tracks (ha : 1 ≤ a) (hm : arcCount G ≤ m)
    (hw : W.card ≤ k+1) (I : Finset V) {z : ℕ}
    (hz : z = 0 ∨ I.card ≤ k ∧ W \ I ≠ ∅ ∧ z = reserve k (Fintype.card V + m)) :
    Tracks k (measuredBranch G W k I)
      (branch disjointSolver G W k (charge a 34 (Fintype.card V) m k) I)
        z (Fintype.card V + m) := by
  simp only [measuredBranch,branch]
  by_cases hi : I.card ≤ k
  · rw [if_pos hi,if_pos hi]
    by_cases he : W \ I = ∅
    · rw [if_pos he,if_pos he]
      have := hz.resolve_right (fun h => h.2.1 he)
      exact ⟨rfl,by dsimp; omega,fun X hx => by cases hx; exact hi⟩
    rw [if_neg he,if_neg he]
    have hW := nonempty_iff_ne_empty.mpr he
    refine ⟨congrArg (Option.map (I ∪ ·)) (measuredCall_out (G := remove G I) hW (k-I.card)),?_,?_⟩
    · let n := Fintype.card V
      have hcall : 2 * (measuredCall (remove G I) (W \ I) (k-I.card)).work ≤
          charge a 34 n m k :=
        (call_slack hW ha _).trans (charge_dominates
          ((card_le_card sdiff_subset).trans hw) (Nat.sub_le _ _) le_rfl
          ((arcCount_remove_le _ _).trans hm))
      have hz' : z ≤ reserve k (n+m) := hz.elim (fun h => h.le.trans (Nat.zero_le _))
        (fun h => h.2.2.le)
      have := reserve_le a k n m
      change (measuredCall (remove G I) (W \ I) (k-I.card)).work +
        (n+arcCount G) + z ≤ charge a 34 n m k + (n+m)
      omega
    · intro X hx
      obtain ⟨Y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
      have hh := measuredCall_budget _ _ _ Y hy
      exact (card_union_le _ _).trans (by omega)
  · rw [if_neg hi,if_neg hi]
    have := hz.resolve_right (fun h => hi h.1)
    exact ⟨rfl,by dsimp; omega,fun _ h => by contradiction⟩

def measuredCompress (G : V → V → Prop) (W : Finset V) (k : ℕ) : Run V :=
  trial (measuredBranch G W k) (guesses W)

private theorem compress_tracks (ha : 1 ≤ a) (hm : arcCount G ≤ m)
    (hw : W.card ≤ k+1) (hne : W.Nonempty) :
    Tracks k (measuredCompress G W k)
      (compress disjointSolver G W k (charge a 34 (Fintype.card V) m k))
      ((3*k+10)*(Fintype.card V + m)) 0 := by
  rw [compress_eq,measuredCompress]
  obtain ⟨L,he⟩ := guesses_head W
  rw [he]
  have h := trial_head (fun j => branch_tracks ha hm hw j (.inl rfl))
    (branch_tracks ha hm hw ∅ (.inr ⟨by simp,by simpa using hne.ne_empty,rfl⟩)) L
  refine ⟨h.out,?_,h.budget⟩
  have hh := h.work
  have len : (∅ :: L).length ≤ 2^(k+1) := by
    rw [← he,guesses_length]
    exact Nat.pow_le_pow_right (by decide) hw
  have hlen := Nat.mul_le_mul_right (Fintype.card V + m) len
  rw [reserve,add_mul] at hh
  omega

/-- Each attempted insertion costs a scan, including insertions for which
the current solution still fits and no compression takes place. -/
def measuredRestore (G : V → V → Prop) (k : ℕ) (v : V) (X : Finset V) : Run V :=
  let n := Fintype.card V + arcCount G
  if (insert v X).card ≤ k then ⟨some (insert v X),n⟩
  else
    let s := measuredCompress G (insert v X) k
    ⟨s.out,n + s.work⟩

def measuredInsert (k : ℕ) (G : V → V → Prop) : List V → Run V
  | [] => ⟨some ∅,0⟩
  | v :: L =>
    let r := measuredInsert k (remove G {v}) L
    match r.out with
    | none => r
    | some X =>
      let s := measuredRestore G k v X
      ⟨s.out,r.work+s.work⟩

/-- Retain a reserve once some inserted vertex is absent from the output.
At that point a compression has taken place. Uncharged insertions at the
end of a run are paid from the current set's intersection with L. -/
private def keep (k : ℕ) (L : List V) : Option (Finset V) → ℕ
  | none => 2*k+8
  | some X => if L.toFinset ⊆ X then 0 else 2*k+8

private def debt (L : List V) : Option (Finset V) → ℕ
  | none => 0
  | some X => (X ∩ L.toFinset).card

omit [Fintype V] in
private theorem debt_le {L : List V} {X : Finset V} (h : X.card ≤ k) :
    debt L (some X) ≤ k := (card_le_card inter_subset_left).trans h

omit [Fintype V] in
private theorem debt_step {v : V} {L : List V} (hv : v ∉ L) :
    debt (v :: L) (some (insert v X)) = debt L (some X) + 1 := by
  simp only [debt,List.toFinset_cons,←insert_inter_distrib]
  rw [card_insert_of_notMem]
  exact fun h => hv (List.mem_toFinset.mp (mem_inter.mp h).2)

omit [Fintype V] in
private theorem keep_step (v : V) (L : List V) :
    keep k (v :: L) (some (insert v X)) ≤ keep k L (some X) := by
  simp only [keep,List.toFinset_cons]
  split
  · exact Nat.zero_le _
  next h =>
    rw [if_neg (fun hs : L.toFinset ⊆ X => h (insert_subset_insert v hs))]

omit [Fintype V] in
private theorem keep_le (k : ℕ) (L : List V) (r : Option (Finset V)) :
    keep k L r ≤ 2*k+8 := by
  cases r with
  | none => exact le_rfl
  | some X => rw [keep]; split <;> omega

private def plainRestore (G : V → V → Prop) (k t : ℕ) (v : V) (X : Finset V) : Run V :=
  if (insert v X).card ≤ k then ⟨some (insert v X), 0⟩
  else compress disjointSolver G (insert v X) k t

private theorem restore_step (ha : 1 ≤ a) (hm : arcCount G ≤ m)
    {L : List V} {v : V} (hv : v ∉ L) {x y : Run V} (he : x.out = some X)
    (h : Tracks k x y (keep k L x.out * (Fintype.card V + m))
      (debt L x.out * (Fintype.card V + m))) :
    let l := measuredRestore G k v X
    let r := plainRestore G k (charge a 34 (Fintype.card V) m k) v X
    Tracks k ⟨l.out,x.work+l.work⟩ ⟨r.out,y.work+r.work⟩
      (keep k (v::L) l.out * (Fintype.card V + m))
      (debt (v::L) l.out * (Fintype.card V + m)) := by
  have hh := h.work
  rw [he] at hh
  have hx := h.budget X he
  simp only [measuredRestore,plainRestore]
  split
  next hi =>
    refine ⟨rfl,?_,fun Y hY => by cases hY; exact hi⟩
    rw [debt_step hv,Nat.succ_mul]
    have hs := Nat.mul_le_mul_right (Fintype.card V+m) (keep_step (X := X) (k := k) v L)
    dsimp only
    omega
  next hi =>
    have hc := compress_tracks ha hm ((card_insert_le v X).trans (Nat.succ_le_succ hx))
      (insert_nonempty v X)
    refine ⟨hc.out,?_,hc.budget⟩
    let n := Fintype.card V+m
    have hs := hc.work
    have hk := Nat.mul_le_mul_right n (keep_le k (v::L) (measuredCompress G (insert v X) k).out)
    have hd := Nat.mul_le_mul_right n (debt_le (L := L) hx)
    simp only [n,add_mul,mul_assoc] at hs hk hd
    dsimp only
    omega

private theorem insert_tracks (ha : 1 ≤ a) (hm : arcCount G ≤ m) {L : List V}
    (hL : L.Nodup) :
    let r := measuredInsert k G L
    Tracks k r (insertAll disjointSolver k (charge a 34 (Fintype.card V) m k) G L)
      (keep k L r.out * (Fintype.card V + m))
      (debt L r.out * (Fintype.card V + m)) := by
  induction L generalizing G with
  | nil =>
    refine ⟨rfl,?_,fun X hx => by cases hx; simp⟩
    simp [measuredInsert,insertAll,keep,debt]
  | cons v L ih =>
    obtain ⟨hv,hL⟩ := List.nodup_cons.mp hL
    have h := ih ((arcCount_remove_le G {v}).trans hm) hL
    cases e : (measuredInsert k (remove G {v}) L).out with
    | none =>
      simp only [measuredInsert,insertAll,← h.out,e]
      simp only [e,keep,debt] at h
      exact h
    | some X =>
      simp only [measuredInsert,insertAll,← h.out,e]
      exact restore_step ha hm hv e h

/-- Each budget tried pays two scans for initialization and transition.
A previous failed budget has enough reserve to pay a final budget that
may need no compression. -/
def measuredLeast (G : V → V → Prop) (L : List V) : ℕ → Run V
  | 0 =>
    let s := measuredInsert 0 G L
    ⟨s.out,2*(Fintype.card V + arcCount G) + s.work⟩
  | k+1 =>
    let r := measuredLeast G L k
    match r.out with
    | some _ => r
    | none =>
      let s := measuredInsert (k+1) G L
      ⟨s.out,r.work + 2*(Fintype.card V + arcCount G) + s.work⟩

private def carry (k : ℕ) : Option (Finset V) → ℕ
  | none => 2*k+6
  | some _ => 0

private theorem least_tracks (ha : 1 ≤ a) (G : V → V → Prop) {L : List V}
    (hL : L.Nodup) (hne : L.toFinset ≠ ∅) (k : ℕ) :
    let r := measuredLeast G L k
    Tracks k r (least disjointSolver G L (charge a 34 (Fintype.card V) (arcCount G)) k)
      (carry k r.out * (Fintype.card V + arcCount G)) 0 := by
  induction k with
  | zero =>
    have h := insert_tracks (G := G) (k := 0) ha le_rfl hL
    refine ⟨h.out,?_,h.budget⟩
    have hw := h.work
    simp only [measuredLeast,least]
    cases e : (measuredInsert 0 G L).out with
    | none =>
      simp only [e,keep,debt,carry,zero_mul] at hw ⊢
      omega
    | some X =>
      have hx : X = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (h.budget X e))
      subst X
      have hsub : ¬ L.toFinset ⊆ ∅ := fun hs => hne (subset_empty.mp hs)
      simp only [e,keep,debt,carry,zero_mul,if_neg hsub,empty_inter,card_empty] at hw ⊢
      omega
  | succ k ih =>
    cases e : (measuredLeast G L k).out with
    | some X =>
      simp only [measuredLeast,least,← ih.out,e,carry]
      exact ⟨ih.out,by have ht := ih.work; omega,fun Y h => (ih.budget Y h).trans (Nat.le_succ _)⟩
    | none =>
      simp only [measuredLeast,least,← ih.out,e]
      have h := insert_tracks (G := G) (k := k+1) ha le_rfl hL
      refine ⟨h.out,?_,h.budget⟩
      have hr := ih.work
      have ht := h.work
      simp only [e,carry] at hr
      dsimp only
      cases e' : (measuredInsert (k+1) G L).out with
      | none =>
        simp only [e',keep,debt,carry,zero_mul,add_mul,mul_assoc] at hr ht ⊢
        omega
      | some X =>
        have hd := Nat.mul_le_mul_right (Fintype.card V + arcCount G) (debt_le (L := L) (h.budget X e'))
        simp only [e',carry,zero_mul,add_mul,mul_assoc,one_mul] at hr ht hd ⊢
        omega

end Search

/-- The order is identical to the one used by oracle. -/
def measuredOracle : KnownOracle V :=
  letI := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  fun G W k =>
    if W = ∅ then ⟨some ∅,0⟩
    else measuredLeast G (W.sort (· ≤ ·)) k

/-- The comparison holds even on arbitrary input sets W. A known feedback
set is required only for the separate correctness result. -/
theorem measuredOracle_spec [d : DecidableEq V] (ha : 1 ≤ a) (G : V → V → Prop)
    (W : Finset V) (k : ℕ) :
    (measuredOracle G W k).out = (oracle disjointSolver a 34 G W k).out ∧
    (measuredOracle G W k).work ≤ (oracle disjointSolver a 34 G W k).work := by
  let ord := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hde : d = ord.toDecidableEq := Subsingleton.elim _ _
  subst d
  unfold measuredOracle oracle
  simp only [minimum]
  split
  · exact ⟨rfl,le_rfl⟩
  next hn =>
    have h := least_tracks ha G (sort_nodup W (· ≤ ·)) (by simpa using hn) k
    exact ⟨h.out,by have hw := h.work; omega⟩

theorem measuredOracle_bound (ha : 1 ≤ a) :
    KnownBound (fun k => 2 * psi a 34 k) (measuredOracle (V := V)) := by
  intro G W k hW
  obtain ⟨h,ht⟩ := oracle_bound disjoint_correct a 34 G W k hW
  obtain ⟨he,hle⟩ := measuredOracle_spec ha G W k
  refine ⟨?_,hle.trans ht⟩
  unfold Minimum Correct
  rw [he]
  exact h

end
end DFVS.Compression
