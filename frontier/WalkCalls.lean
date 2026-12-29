import DFVS.RamDisjoint

/-! # Splits, subset chains and cuts in a ticket -/
namespace DFVS.Flat.WalkCalls
open Indexed (Code Mask State)
open Finset RamTicket
variable {V α β : Type} {h b i : ℕ}

structure Node (h b i : ℕ) where
  p : Profile h b
  t : Meta p
  r : p.Masks
  a : ℕ
  hi : i < t.L
  ha : a ∈ starts p.H p.r (i+1)
  split : p.Split i a

inductive Request (V : Type) (h b : ℕ) where
  | cut (W C L U : Mask V) (k j : ℕ) (small : k ≤ b)
  | branch {i : ℕ} (z : Node h b i) (W L : Mask V) (x : State V)

variable [DecidableEq V] [Fintype V] {d : Indexed.Data V}

def Node.run (z : Node h b i) (d : Indexed.Data V) (W L : Mask V) (x : State V) :
    Code (ℕ → Mask V) := do
  let A ← d.nested z.t W z.r i
  d.divideAt z.t W i z.a A L x z.split

def total (f : Request V h b → ℕ) (L : List (Request V h b)) := (L.map f).sum

def debit (d : Indexed.Data V) : Request V h b → ℕ
  | .cut W C L U k j _ => (d.chooseCut W C L U k j).time + (4*d.vs.length+2)
  | .branch z W L x => (z.run d W L x).time

inductive Flow (d : Indexed.Data V) (W : Mask V) :
    ℕ → (ℕ → Mask V) → State V → List (Request V h b) → State V → Prop where
  | still (i : ℕ) (P : ℕ → Mask V) (x : State V) : Flow d W i P x [] x
  | cut (P : ℕ → Mask V) (a : ℕ) (ha : 1 ≤ a ∧ a ≤ h) (C U : Mask V) (k j : ℕ) (hk : k ≤ b) :
      Flow d W 0 P (C,U) [.cut W C (P a) U k j hk]
        ((d.materialize (Indexed.cup C (d.chooseCut W C (P a) U k j).val)).val,
         (d.materialize (Indexed.diff U (P a))).val)
  | branch {i : ℕ} (z : Node h b i) (P : ℕ → Mask V) {x y : State V} {l : List (Request V h b)}
      (body : Flow d W i (z.run d W (P z.a) x).val x l y) :
      Flow d W (i+1) P x (.branch z W (P z.a) x :: l) y
  | seq {i : ℕ} {P : ℕ → Mask V} {x y z : State V} {l r : List (Request V h b)}
      (left : Flow d W i P x l y) (right : Flow d W i P y r z) : Flow d W i P x (l++r) z

structure Plan (d : Indexed.Data V) (W : Mask V) (h b i : ℕ) (P : ℕ → Mask V)
    (a : Code α) (x y : State V) where
  requests : List (Request V h b)
  paid : total (debit d) requests ≤ a.time
  flow : Flow d W i P x requests y

variable {x y z : State V} {W : Mask V} {P : ℕ → Mask V}
def skip (a : Code α) : Plan d W h b i P a x x := ⟨[],Nat.zero_le _,.still i P x⟩

def bind {a : Code α} {f : α → Code β} (p : Plan d W h b i P a x y) (t : Plan d W h b i P (f a.val) y z) :
    Plan d W h b i P (a >>= f) x z :=
  ⟨p.requests ++ t.requests,by
    have := p.paid
    have := t.paid
    simp only [total,List.map_append,List.sum_append,Code.time_bind] at *
    omega,p.flow.seq t.flow⟩

variable {p : Profile h b} (t : Meta p) (d : Indexed.Data V) (W : Mask V)

def bottom (r : p.Cuts) (j : ℕ) (P : ℕ → Mask V) (x : State V) :
    Plan d W h b 0 P (d.bottom t W r j (P j) x) x (d.bottom t W r j (P j) x).val := by
  rw [Indexed.Data.bottom]
  split
  next hj =>
    have hk : (t.del j).val ≤ b := by
      rw [t.del_val]
      exact width_bound p ⟨j,mem_Icc.mpr hj⟩
    refine ⟨[.cut W x.1 (P j) x.2 _ (r ⟨j,mem_Icc.mpr hj⟩).val hk],?_,?_⟩
    · simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,debit,
        Code.time_bind,Code.time_pure,Indexed.Data.time_materialize]
      omega
    · simp only [Code.val_bind,Code.val_pure]
      exact .cut P j ⟨hj.1,hj.2.trans p.ht⟩ _ _ _ _ hk
  · exact skip _

def descend (u : Node h b i) (P : ℕ → Mask V) (x : State V) {f : (ℕ → Mask V) → Code β}
    (tail : Plan d W h b i (u.run d W (P u.a) x).val (f (u.run d W (P u.a) x).val) x y) :
    Plan d W h b (i+1) P (do
      let A ← d.nested u.t W u.r i
      let F ← d.divideAt u.t W i u.a A (P u.a) x u.split
      f F) x y :=
  ⟨.branch u W (P u.a) x :: tail.requests,by
    have := tail.paid
    simp only [total,List.map_cons,List.sum_cons,debit,Node.run,Code.time_bind,Code.val_bind] at *
    omega,.branch u P tail.flow⟩

def children (i a : ℕ) (P : ℕ → Mask V) (sub : ℕ → State V → Code (State V)) (run : ∀ j x, Plan d W h b i P (sub j x) x (sub j x).val)
    (m c : ℕ) (x : State V) : Plan d W h b i P (Indexed.children t i a sub m c x) x
      (Indexed.children t i a sub m c x).val := by
  induction m generalizing c x with
  | zero => rw [Indexed.children]; exact skip _
  | succ m ih =>
    rw [Indexed.children]
    split
    · exact bind (skip _) (bind (run _ _) (ih _ _))
    · exact skip _

set_option maxHeartbeats 1500000 in
def traverse (r : p.Ticket) (i a : ℕ) (P : ℕ → Mask V) (x : Indexed.State V) :
    Plan d W h b i P (d.traverse t W r i a (P a) x) x (d.traverse t W r i a (P a) x).val := by
  induction i generalizing a P x with
  | zero =>
    rw [Indexed.Data.traverse]
    exact bottom t d W r.2.1 a P x
  | succ i ih =>
    rw [Indexed.Data.traverse]
    split
    next hi =>
      simp only [Code.val_bind]
      refine bind (skip _) ?_
      split
      next ha =>
        have hi' : i ∈ range (levels p.H) := mem_range.mpr (t.levels_eq ▸ hi)
        have ha' : a ∈ starts p.H p.r (i+1) := of_decide_eq_true
          (by rw [← t.start_val,← (attach (t.start (i+1) a)).val.property]; exact ha)
        simp only [Code.val_bind]
        refine descend d W (i := i) ⟨p,t,r.1,a,hi,ha',r.2.2 ⟨i,hi'⟩ ⟨a,ha'⟩⟩ P x (bind (skip _) ?_)
        exact children t d W _ _ _ _ (fun j y => ih j _ y) _ _ _
      · exact skip _
    · exact skip _

def ticket (r : Branch h b) :
    Plan d W h b (prepare r.1).val.L (fun _ => W) (d.run (prepare r.1).val W r.2) (Indexed.zero,W)
      (d.run (prepare r.1).val W r.2).val :=
  traverse (prepare r.1).val d W r.2 _ 1 (fun _ => W) (Indexed.zero,W)

end DFVS.Flat.WalkCalls
