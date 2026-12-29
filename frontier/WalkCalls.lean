import DFVS.RamDisjoint

/-! # The actual cut and trace-selection calls of one ticket -/
namespace DFVS.Flat.WalkCalls
open Indexed (Code Mask)
open Finset RamTicket
variable {V α β : Type} {h b : ℕ}

inductive Request (V : Type) (h b : ℕ) where
  | cut (W C S U : Mask V) (k j : ℕ) (small : k ≤ b)
  | gate (W C S T : Mask V) (D s j : ℕ)

variable [DecidableEq V] [Fintype V] {d : Indexed.Data V}
def call (d : Indexed.Data V) : Request V h b → Code (Mask V)
  | .cut W C S U k j _ => d.chooseCut W C S U k j
  | .gate W C S T D s j => d.traceChoice W C S T h b D s j

def total (f : Request V h b → ℕ) (L : List (Request V h b)) := (L.map f).sum

structure Plan (d : Indexed.Data V) (h b : ℕ) (a : Code α) where
  requests : List (Request V h b)
  paid : total (fun u => (call d u).time) requests ≤ a.time

def skip (a : Code α) : Plan d h b a := ⟨[],Nat.zero_le _⟩

def one (d : Indexed.Data V) (u : Request V h b) : Plan d h b (call d u) :=
  ⟨[u],by simp [total]⟩

def bind {a : Code α} {f : α → Code β} (p : Plan d h b a) (t : Plan d h b (f a.val)) :
    Plan d h b (a >>= f) :=
  ⟨p.requests ++ t.requests,by
    have := p.paid
    have := t.paid
    simp only [total,List.map_append,List.sum_append,Code.time_bind] at *
    omega⟩

variable {p : Profile h b} (t : Meta p) (d : Indexed.Data V) (W : Mask V)

def bottom (r : p.Cuts) (j : ℕ) (L : Mask V) (x : Indexed.State V) :
    Plan d h b (d.bottom t W r j L x) := by
  rw [Indexed.Data.bottom]
  split
  next hj =>
    have hk : (t.del j).val ≤ b := by
      rw [t.del_val]
      exact width_bound p ⟨j,mem_Icc.mpr hj⟩
    refine bind (skip _) ?_
    exact bind (one d (.cut W x.1 L x.2 (t.del j).val (r ⟨j,mem_Icc.mpr hj⟩).val hk))
      (skip _)
  · exact skip _

def divide (i a : ℕ) (A L : Mask V) (x : Indexed.State V) (r : p.Split i a) :
    Plan d h b (d.divideAt t W i a A L x r) := by
  unfold Indexed.Data.divideAt
  refine bind (skip _) (bind (skip _) (bind (skip _) (bind ?_ (skip _))))
  split
  · exact skip _
  · exact one d (.gate W x.1 L _ _ _ _)

def children (i a : ℕ) (sub : ℕ → α → Code α) (run : ∀ j x, Plan d h b (sub j x))
    (m c : ℕ) (x : α) : Plan d h b (Indexed.children t i a sub m c x) := by
  induction m generalizing c x with
  | zero => rw [Indexed.children]; exact skip _
  | succ m ih =>
    rw [Indexed.children]
    split
    · exact bind (skip _) (bind (run _ _) (ih _ _))
    · exact skip _

def traverse (r : p.Ticket) (i a : ℕ) (L : Mask V) (x : Indexed.State V) :
    Plan d h b (d.traverse t W r i a L x) := by
  induction i generalizing a L x with
  | zero =>
    rw [Indexed.Data.traverse]
    exact bottom t d W r.2.1 a L x
  | succ i ih =>
    rw [Indexed.Data.traverse]
    split
    · refine bind (skip _) ?_
      split
      · refine bind (skip _) (bind (divide t d W _ _ _ _ _ _) (bind (skip _) ?_))
        exact children t d _ _ _ (fun j y => ih j _ y) _ _ _
      · exact skip _
    · exact skip _

def ticket (r : Branch h b) :
    Plan d h b (d.run (prepare r.1).val W r.2) :=
  traverse (prepare r.1).val d W r.2 _ 1 W (Indexed.zero,W)

end DFVS.Flat.WalkCalls
