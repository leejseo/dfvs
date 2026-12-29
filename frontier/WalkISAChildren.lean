import WalkISAMotion
/-! # Concatenating the children of one interval -/
namespace DFVS.Flat.WalkISA
open Indexed (Code Mask State)
open WalkCalls (Node total ticket)
open Finset RamTicket
variable {h b i j a m c : ℕ} {p : Profile h b} {t : Meta p} {r : p.Ticket}
  {V : Type} [DecidableEq V] [Fintype V] {d : Indexed.Data V} {W : Mask V}
  {P : ℕ → Mask V} {x : State V} {u : Cursor}

def Ordered (t : Meta p) (r : p.Ticket) (d : Indexed.Data V) (W : Mask V)
    (x : State V) (P : ℕ → Mask V) (i : ℕ)
    (req : List (WalkCalls.Request V h b)) (y : State V) (u v : Cursor) :=
  ∃ A n, Route d W (decide (t.L = i)) i P x req y A ∧
    Motion t r u v A n ∧ n ≤ total (WalkRun.price d) req

def traverse (t : Meta p) (r : p.Ticket) (d : Indexed.Data V) (W : Mask V) (i : ℕ) :=
  ∀ {j : ℕ}, j ∈ starts p.H p.r i → ∀ {u : Cursor}, Entry p i (stop p.H p.r i j) u →
    ∀ P x, Ordered t r d W x P i (WalkCalls.traverse t d W r i j P x).requests
      (d.traverse t W r i j (P j) x).val u (.seek (j-1))

def output (t : Meta p) (r : p.Ticket) (d : Indexed.Data V) (W : Mask V)
    (i a : ℕ) (P : ℕ → Mask V) (m c : ℕ) (x : State V) :=
  (Indexed.children t i a (fun j => d.traverse t W r i j (P j)) m c x).val

theorem descend {P : ℕ → Mask V} {x : State V}
    (hi : i < t.L) (ha : a ∈ starts p.H p.r (i+1)) (sub : traverse t r d W i)
    (fuel : c+1 ≤ a+m) (lo : a ≤ c+1)
    (pc : (u = .direct i c ∧ c = stop p.H p.r (i+1) a) ∨
      (u = .seek c ∧ c < stop p.H p.r (i+1) a))
    (stay : ∀ j ∈ starts p.H p.r i, j ∈ Icc a c → stop p.H p.r i j ≤ c) :
    Ordered t r d W x P i (sons t d W r i a P m c x).requests
      (output t r d W i a P m c x) u (.seek (a-1)) := by
  have loA := (mem_starts.mp ha).1
  have bounds := stop_bounds ha
  have left := starts_nested (Nat.le_succ i) ha
  induction m generalizing x c u with
  | zero =>
    have eq : c < a := by omega
    have est : u = .seek (a-1) := by rcases pc with ⟨h,h'⟩|⟨h,h'⟩ <;> simp [h] <;> omega
    rw [est,noChild t d W r P x eq]
    exact ⟨[],0,.still ..,.stay _,Nat.zero_le _⟩
  | succ m ih =>
    by_cases atA : a ≤ c
    case neg =>
      have est : u = .seek (a-1) := by rcases pc with ⟨h,h'⟩|⟨h,h'⟩ <;> simp [h] <;> omega
      rw [est,noChild t d W r P x (lt_of_not_ge atA)]
      rw [output,Indexed.children,if_neg atA]
      exact ⟨[],0,.still ..,.stay _,Nat.zero_le _⟩
    let j := (t.pos i c).val
    have cj : c ∈ Icc 1 p.H := mem_Icc.mpr ⟨by omega,by rcases pc with p|p <;> omega⟩
    have loc : j ∈ starts p.H p.r i ∧ c ∈ Icc j (stop p.H p.r i j) := by
      unfold j; rw [t.pos_val]; exact locate_spec cj
    obtain ⟨sj,hm⟩ := loc
    obtain ⟨le,rt⟩ := mem_Icc.mp hm
    have aj : a ≤ j := le_of_not_gt fun e => (stop_lt sj left e).not_ge (atA.trans rt)
    have endJ := le_antisymm (stay j sj (mem_Icc.mpr ⟨aj,le⟩)) rt
    have entry : Entry p i (stop p.H p.r i j) u := by
      rw [endJ]
      rcases pc with ⟨rfl,_⟩|⟨rfl,e⟩
      · exact .direct
      exact .seek (t.levels_eq ▸ hi) a ha atA e
    obtain ⟨A,n,l,mv,cost⟩ := sub sj entry P x
    have bound : j-1 < stop p.H p.r (i+1) a := by rcases pc with p|p <;> omega
    obtain ⟨B,k,b,rest,paid⟩ := ih (x:=(d.traverse t W r i j (P j) x).val)
      (c:=j-1) (u:=.seek (j-1)) (by omega) (by omega) (.inr ⟨rfl,bound⟩)
      (fun a ha m => Nat.le_sub_one_of_lt (stop_lt ha sj (by have := mem_Icc.mp m; omega)))
    rw [atChild t d W r P x atA,output,Indexed.children,if_pos atA,Code.val_bind,Code.val_bind]
    refine ⟨A++B,_,.seq l b,.seq mv rest,?_⟩
    simp only [total,List.map_append,List.sum_append]
    exact Nat.add_le_add cost paid

end DFVS.Flat.WalkISA
