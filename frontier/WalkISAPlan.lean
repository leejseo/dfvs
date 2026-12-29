import WalkISARoute

/-! # Reading the requests of the recursive plan -/
namespace DFVS.Flat.WalkISA
open Indexed (Code Mask State)
open WalkCalls (Plan Node ticket)
open Finset RamTicket
variable {V : Type} [DecidableEq V] [Fintype V] {h b i j a m c : ℕ}
  {p : Profile h b} (t : Meta p) (d : Indexed.Data V) (W : Mask V)
  (r : p.Ticket) (P : ℕ → Mask V) (x : State V)

theorem true_case {α : Sort _} {p : Prop} (hp : p) (dec : Decidable p)
    (n : ¬p → α) (y : p → α) : Decidable.casesOn (motive:=fun _ => α) dec n y = y hp := by
  cases dec with
  | isFalse no => exact False.elim (no hp)
  | isTrue => rfl

theorem true_rec {α : Sort _} {p : Prop} (hp : p) (dec : Decidable p)
    (n : ¬p → α) (y : p → α) : Decidable.rec (motive:=fun _ => α) n y dec = y hp := by
  cases dec with
  | isFalse no => exact False.elim (no hp)
  | isTrue => rfl

theorem cast_requests {α : Type} {d : Indexed.Data V} {W : Mask V} {P : ℕ → Mask V}
    {x y z : State V} {a b' : Code α}
    (e : Plan d W h b i P a x y = Plan d W h b i P b' x z)
    (r : Plan d W h b i P b' x z) (ha : a = b') (hy : y = z) :
    (e.mpr r).requests = r.requests := by
  subst b' z
  rfl

def row (t : Meta p) (r : p.Ticket) (hi : i < t.L) (ha : a ∈ starts p.H p.r (i+1)) :
    Node h b i :=
  ⟨p,t,r.1,a,hi,ha,r.2.2 ⟨i,mem_range.mpr (t.levels_eq ▸ hi)⟩ ⟨a,ha⟩⟩

theorem false_case {α : Sort _} {p : Prop} (hp : ¬p) (dec : Decidable p)
    (n : ¬p → α) (y : p → α) : Decidable.casesOn (motive:=fun _ => α) dec n y = n hp := by
  cases dec with
  | isTrue yes => exact False.elim (hp yes)
  | isFalse => rfl

theorem false_rec {α : Sort _} {p : Prop} (hp : ¬p) (dec : Decidable p)
    (n : ¬p → α) (y : p → α) : Decidable.rec (motive:=fun _ => α) n y dec = n hp := by
  cases dec with
  | isTrue yes => exact False.elim (hp yes)
  | isFalse => rfl

theorem noLeaf (hj : ¬(1 ≤ j ∧ j ≤ p.H)) :
    (WalkCalls.traverse t d W r 0 j P x).requests = [] := by
  change (WalkCalls.bottom t d W r.2.1 j P x).requests = _
  unfold WalkCalls.bottom
  rw [false_case hj]
  erw [cast_requests,cast_requests] <;> simp [Indexed.Data.bottom,hj,WalkCalls.skip]

theorem atLeaf (hj : 1 ≤ j ∧ j ≤ p.H) :
    (WalkCalls.traverse t d W r 0 j P x).requests =
      [.cut W x.1 (P j) x.2 (t.del j).val (r.2.1 ⟨j,mem_Icc.mpr hj⟩).val
        (by rw [t.del_val]; exact width_bound p ⟨j,mem_Icc.mpr hj⟩)] := by
  change (WalkCalls.bottom t d W r.2.1 j P x).requests = _
  unfold WalkCalls.bottom
  rw [true_case hj]
  erw [cast_requests,cast_requests] <;> simp [Indexed.Data.bottom,hj]

abbrev sons (t : Meta p) (d : Indexed.Data V) (W : Mask V) (r : p.Ticket)
    (i a : ℕ) (P : ℕ → Mask V) :=
  WalkCalls.children t d W i a P (fun k y => d.traverse t W r i k (P k) y)
    (fun j y => WalkCalls.traverse t d W r i j P y)

theorem succRec {m : ℕ → Sort _} (a : m 0) (f : (i : ℕ) → m i → m (i+1)) (i : ℕ) :
    Nat.recAux (motive:=m) a f (i+1) = f i (Nat.recAux (motive:=m) a f i) := rfl

theorem req_bind {α β : Type} {d : Indexed.Data V} {W : Mask V} {P : ℕ → Mask V}
    {x y z : State V} {a : Code α} {f : α → Code β}
    (l : Plan d W h b i P a x y) (k : Plan d W h b i P (f a.val) y z) :
    (WalkCalls.bind (f:=f) l k).requests = l.requests ++ k.requests := rfl

theorem req_skip {α : Type} {d : Indexed.Data V} {W : Mask V} {P : ℕ → Mask V}
    {x : State V} {a : Code α} (f : α → Code (State V))
    (k : Plan d W h b i P (f a.val) x (f a.val).val) :
    (WalkCalls.bind (f:=f) (WalkCalls.skip a) k).requests = k.requests := rfl

set_option maxHeartbeats 600000 in
theorem atNode (hi : i < t.L) (ha : a ∈ starts p.H p.r (i+1)) :
    let z := row t r hi ha
    let Q := (z.run d W (P a) x).val
    let e := (t.last (i+1) a).val
    (WalkCalls.traverse t d W r (i+1) a P x).requests =
      .branch z W (P a) x :: (sons t d W r i a Q (e+1-a) e x).requests := by
  unfold WalkCalls.traverse
  rw [succRec]
  dsimp only
  have eq : (RamTicket.attach (t.start (i+1) a)).val.val = true := by simp [ha]
  rw [cast_requests,true_rec hi,cast_requests,cast_requests]
  · rw [true_rec eq,req_bind]
    erw [cast_requests]
    · rfl
    all_goals rw [dif_pos eq]
  all_goals simp [Indexed.Data.traverse,hi,ha]

theorem atChild (h₀ : a ≤ c) :
    let j := (t.pos i c).val
    let y := (d.traverse t W r i j (P j) x).val
    (sons t d W r i a P (m+1) c x).requests =
      (WalkCalls.traverse t d W r i j P x).requests ++
        (sons t d W r i a P m (j-1) y).requests := by
  unfold sons WalkCalls.children
  rw [succRec]
  dsimp only
  rw [cast_requests,true_rec h₀,cast_requests] <;> simp [Indexed.children,h₀,WalkCalls.bind,WalkCalls.skip]

theorem noChild (h₀ : c < a) :
    (sons t d W r i a P m c x).requests = [] := by
  cases m with
  | zero => rfl
  | succ m =>
    unfold sons WalkCalls.children
    rw [succRec]
    dsimp only
    erw [cast_requests,false_rec (not_le.mpr h₀),cast_requests] <;>
      simp [Indexed.children,not_le.mpr h₀,WalkCalls.skip]

end DFVS.Flat.WalkISA
