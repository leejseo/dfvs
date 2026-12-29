import WalkISAPlan

/-! # The stop positions determine the preorder of a sweep -/
namespace DFVS.Flat.WalkISA
open Indexed (Code Mask State)
open WalkCalls (Node total ticket)
open Finset RamTicket
variable {h b i j a m c : ℕ} {p : Profile h b} {t : Meta p} {r : p.Ticket}

/-- At a branch the level of the rightmost child is already known. After
a leaf the controller must determine how far to ascend at the next endpoint. -/
inductive Cursor where
  | direct (level edge : ℕ)
  | seek (edge : ℕ)

inductive Entry (p : Profile h b) (i c : ℕ) : Cursor → Prop where
  | direct : Entry p i c (.direct i c)
  | seek (above : i < levels p.H) (a : ℕ)
      (first : a ∈ starts p.H p.r (i+1)) (left : a ≤ c)
      (inside : c < stop p.H p.r (i+1) a) :
      Entry p i c (.seek c)

def weight (h i : ℕ) := (i+1)*(h+1)

def bottom (t : Meta p) (r : p.Ticket) (ha : 1 ≤ a ∧ a ≤ p.H) : List Job :=
  [reading (decide (t.L = 0)) 0 a, cut (t.del a).val (r.2.1 ⟨a,mem_Icc.mpr ha⟩).val]

def split (t : Meta p) (r : p.Ticket) (hi : i < t.L) (ha : a ∈ starts p.H p.r (i+1)) :=
  let z := row t r hi ha
  [reading (decide (t.L = i+1)) (i+1) a] ++ selects z ++ paint z

inductive Motion (t : Meta p) (r : p.Ticket) : Cursor → Cursor → List Job → ℕ → Prop where
  | stay (x : Cursor) : Motion t r x x [] 0
  | leaf {a : ℕ} {x : Cursor} (ha : 1 ≤ a ∧ a ≤ p.H) (go : Entry p 0 a x) :
      Motion t r x (.seek (a-1)) (bottom t r ha) (weight h 0)
  | node {i a : ℕ} {x : Cursor} (hi : i < t.L) (ha : a ∈ starts p.H p.r (i+1))
      (go : Entry p (i+1) (stop p.H p.r (i+1) a) x) :
      Motion t r x (.direct i (stop p.H p.r (i+1) a)) (split t r hi ha) (weight h (i+1))
  | seq {x y z : Cursor} {A B : List Job} {n k : ℕ}
      (l : Motion t r x y A n) (r' : Motion t r y z B k) :
      Motion t r x z (A++B) (n+k)

def Path (p : Profile h b) (r : p.Ticket) (A : List Job) (m : ℕ) :=
  Motion (RamTicket.prepare p).val r
    (if p.H = 0 then .seek 0 else .direct (levels p.H) p.H) (.seek 0) A m

variable {V : Type} [DecidableEq V] [Fintype V] {d : Indexed.Data V} {W : Mask V}
    {P : ℕ → Mask V} {x : State V} {u : Cursor}

theorem subset (r' : p.Masks) (hd : d.Valid) (hs : (d.card W).val = h) (hi : i ≤ t.L-1) :
    i*(h+1) ≤ ThinNest.cost t d W r' i ∧ (d.card (d.nested t W r' i).val).val ≤ h := by
  have n : h ≤ d.vs.length := by
    rw [← hs,Indexed.Data.val_card]
    exact List.length_filter_le ..
  induction i with
  | zero => exact ⟨by simp,hs.le⟩
  | succ j ih =>
    obtain ⟨l,k⟩ := ih (by omega)
    have yes : j < t.L-1 := hi
    rw [ThinNest.cost,dif_pos yes,Indexed.Data.nested,dif_pos yes,Code.val_bind,Code.val_bind]
    simp only [Indexed.Data.thin,Code.val_bind,if_pos k]
    constructor
    · unfold ThinCounter.cost GateMachine.startCost
      rw [Nat.succ_mul]
      omega
    rw [hd.card] at k ⊢
    exact (Finset.card_le_card (ThinCounter.subset hd _ _ _)).trans k

theorem weight_node (hd : d.Valid) (hs : (d.card W).val = h)
    (z : Node h b i) (L : Mask V) :
    weight h (i+1) ≤ z.price d W L x := by
  have hn : h ≤ d.vs.length := by
    rw [← hs,Indexed.Data.val_card]
    exact List.length_filter_le ..
  have l := (subset (t:=z.t) (i:=i) z.r hd hs (by have := z.hi; omega)).1
  unfold weight Node.price Node.overhead
  rw [Nat.succ_mul,Nat.succ_mul]
  omega

end DFVS.Flat.WalkISA
