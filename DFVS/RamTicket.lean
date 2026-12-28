import DFVS.RamTicketCode
import DFVS.RamTicketProfile

/-!
# A streaming enumeration of every profile and ticket

The program runs two nested tail-recursive countdowns. For each valid
outer code it constructs the decoder for that profile, visits each
ticket, then discards the decoder. The lists below specify the traversal
order only. Neither the program nor its cost accumulator uses them.

The counter measures loop transitions, binary parser calls and nodes
constructed and visited in mixed-radix tables, including binomial loops. The argument supplied to
the fold accounts separately for work performed with a ticket.
-/
namespace DFVS.RamTicket

variable {A : Type} {α : Type*} {h b : ℕ}

namespace Index

/-- Tail recursion avoids a stack proportional to the number of codes. -/
private def down {n : ℕ} (step : α → Fin n → α) : (k : ℕ) → k ≤ n → α → α
  | 0, _, z => z
  | k+1, hk, z => down step k (Nat.le_of_succ_le hk) (step z ⟨k,hk⟩)

private theorem down_list {n : ℕ} (step : α → Fin n → α) (k : ℕ) (hk : k ≤ n) (z : α) :
    down step k hk z =
      (List.ofFn (fun i : Fin k => Fin.castLE hk i)).reverse.foldl step z := by
  induction k generalizing z with
  | zero => simp [down]
  | succ k ih =>
    rw [down,ih,List.ofFn_succ' (n := k),List.concat_eq_append,List.reverse_append]
    rfl

/-- A specification list, in the order of the counter. -/
def order (a : Index A) : List A :=
  (List.ofFn (fun i : Fin a.limit => i)).reverse.map (fun i => (a.decode i).1)

theorem order_mem (a : Index A) (x : A) : x ∈ a.order := by
  obtain ⟨i,hi⟩ := a.bij.surjective x
  exact List.mem_map.mpr ⟨i,by simp [List.mem_ofFn],hi⟩

theorem order_nodup (a : Index A) : a.order.Nodup :=
  (List.nodup_reverse.mpr (List.nodup_ofFn.mpr Function.injective_id)).map a.bij.injective

@[simp] theorem order_length (a : Index A) : a.order.length = a.limit := by simp [order]

/-- The initial charge counts construction of the decoder and the final
stop. Each other iteration counts one loop transition, all visits to the
decoder and the charge returned by the callback. -/
def walk (a : Index A) (f : α → A → α × ℕ) (z : α) : α × ℕ :=
  down (fun s i =>
    let x := a.decode i
    let r := f s.1 x.1
    (r.1, s.2 + (x.2+1) + r.2)) a.limit le_rfl (z, a.setup+1)

private theorem walk_list (a : Index A) (f : α → A → α × ℕ) (z : α) :
    a.walk f z = a.order.foldl
      (fun s x => ((f s.1 x).1,s.2 + (a.nodes+1) + (f s.1 x).2)) (z,a.setup+1) := by
  rw [walk,down_list,order,List.foldl_map]
  simp only [a.charge]
  rfl

theorem walk_result (a : Index A) (f : α → A → α × ℕ) (z : α) :
    (a.walk f z).1 = a.order.foldl (fun s x => (f s x).1) z := by
  rw [walk_list]
  generalize a.nodes+1 = k
  generalize a.order = L
  suffices ∀ (z : α) (c : ℕ),
      (L.foldl (fun s x => ((f s.1 x).1,s.2 + k + (f s.1 x).2)) (z,c)).1 =
        L.foldl (fun s x => (f s x).1) z from this z (a.setup+1)
  induction L with
  | nil => exact fun _ _ => rfl
  | cons x L ih => exact fun _ _ => ih _ _

theorem walk_bound (a : Index A) (f : α → A → α × ℕ) (z : α)
    (price : A → ℕ) (hp : ∀ s x, (f s x).2 ≤ price x) :
    (a.walk f z).2 ≤ a.limit*(a.nodes+1) + (a.setup+1) + (a.order.map price).sum := by
  rw [walk_list,← a.order_length]
  generalize a.nodes+1 = k
  generalize a.order = L
  suffices ∀ (z : α) (c : ℕ),
      (L.foldl (fun s x => ((f s.1 x).1,s.2 + k + (f s.1 x).2)) (z,c)).2 ≤
        L.length*k + c + (L.map price).sum from this z (a.setup+1)
  induction L with
  | nil => simp
  | cons x L ih =>
    intro z c
    have h := ih (f z x).1 (c+k+(f z x).2)
    have ht := hp z x
    simp only [List.foldl_cons,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

end Index

def outer (h b : ℕ) : Index (Outer h b) :=
  (Index.digit (2^h)).pair (Index.digit (2^(h+b)))

theorem outer_limit (h b : ℕ) : (outer h b).limit = 2^(2*h+b) := by
  change 2^h * 2^(h+b) = _
  rw [← pow_add,← add_assoc,two_mul]

/-- Specification of the contribution of a single outer code. -/
def group (a : Outer h b) : List (Branch h b) :=
  match (parseOuter a).1 with
  | none => []
  | some p => (ticket p).order.map (Sigma.mk p)

def schedule (h b : ℕ) : List (Branch h b) :=
  (outer h b).order.flatMap group

theorem group_mem {a : Outer h b} {p : Profile h b} {t : p.Ticket} :
    (⟨p,t⟩ : Branch h b) ∈ group a ↔ encode p = a := by
  constructor
  · intro h
    unfold group at h
    split at h
    · contradiction
    next q he =>
      obtain ⟨r,_,heq⟩ := List.mem_map.mp h
      have hp : q = p := congrArg Sigma.fst heq
      subst q
      exact encode_parse he
  · intro e
    subst a
    rw [group,parse_encode]
    exact List.mem_map.mpr ⟨t,Index.order_mem _ _,rfl⟩

theorem schedule_mem (q : Branch h b) : q ∈ schedule h b := by
  obtain ⟨p,t⟩ := q
  exact List.mem_flatMap.mpr ⟨encode p,Index.order_mem _ _,group_mem.mpr rfl⟩

theorem schedule_nodup (h b : ℕ) : (schedule h b).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    unfold group
    split
    · exact List.nodup_nil
    next p _ =>
      apply (ticket p).order_nodup.map
      intro x y he
      cases he
      rfl
  · apply (outer h b).order_nodup.imp
    intro a a' hn
    rintro ⟨p,t⟩ hu hv
    exact hn ((group_mem.mp hu).symm.trans (group_mem.mp hv))

theorem schedule_perm (h b : ℕ) :
    (schedule h b).Perm (Finset.univ : Finset (Branch h b)).toList := by
  apply (List.perm_ext_iff_of_nodup (schedule_nodup h b) (Finset.nodup_toList _)).mpr
  intro q
  simp only [schedule_mem,Finset.mem_toList,Finset.mem_univ]

theorem schedule_length (h b : ℕ) :
    (schedule h b).length = Fintype.card (Branch h b) := by
  rw [(schedule_perm h b).length_eq,Finset.length_toList,Finset.card_univ]

theorem schedule_sharp (h b : ℕ) :
    (schedule h b).length ≤ 2^(b*logStar h + 24*(h+b)) :=
  (schedule_length h b).trans_le (branches_sharp h b)

private def emit (visit : α → Branch h b → α) (s : α) (a : Outer h b) : α × ℕ :=
  let r := parseOuter a
  match r.1 with
  | none => (s,r.2)
  | some p =>
    let x := (ticket p).walk (fun z t => (visit z ⟨p,t⟩,0)) s
    (x.1,r.2 + x.2)

def countedFold (h b : ℕ) (visit : α → Branch h b → α) (init : α) : α × ℕ :=
  (outer h b).walk (emit visit) init

def fold (h b : ℕ) (visit : α → Branch h b → α) (init : α) : α :=
  (countedFold h b visit init).1

private theorem emit_result (visit : α → Branch h b → α) (s : α) (a : Outer h b) :
    (emit visit s a).1 = (group a).foldl visit s := by
  simp only [emit,group]
  split
  · rfl
  · rw [List.foldl_map]
    exact Index.walk_result _ _ _

/-- Folding over the proof-only list and running the program give
the same answer for any accumulator and callback. -/
theorem fold_eq (visit : α → Branch h b → α) (init : α) :
    fold h b visit init = (schedule h b).foldl visit init := by
  simp only [fold,countedFold,Index.walk_result,emit_result,schedule,List.foldl_flatMap]

/-- Include parsing the two vectors and one loop step besides the
structural bound on the decoder. -/
def price (h b : ℕ) := 16*(h+1)^3 + 2*h+b+4

private theorem emit_bound (visit : α → Branch h b → α) (s : α) (a : Outer h b) :
    (emit visit s a).2 ≤ ((group a).length+1) * price h b := by
  simp only [emit,group,parse_cost]
  split
  · simp [price]
    omega
  next p _ =>
    have hwalk := (ticket p).walk_bound (fun z t => (visit z ⟨p,t⟩,0)) s
      (fun _ => 0) (fun _ _ => le_rfl)
    simp only [List.length_map,Index.order_length]
    have hzero (L : List p.Ticket) : (L.map (fun _ => 0 : p.Ticket → ℕ)).sum = 0 := by
      induction L <;> simp_all only [List.map_nil,List.map_cons,List.sum_nil,List.sum_cons,zero_add]
    rw [hzero,add_zero] at hwalk
    have ht := Nat.mul_le_mul_left (ticket p).limit (Nat.succ_le_succ (ticket_nodes p))
    have hs := ticket_setup p
    rw [Nat.succ_mul (ticket p).limit]
    have hx : 16*(h+1)^3+1 ≤ price h b := by unfold price; omega
    have hu := Nat.mul_le_mul_left (ticket p).limit hx
    simp only [price,Nat.succ_eq_add_one] at ht hu ⊢
    omega

private theorem total_price (L : List (Outer h b)) :
    (L.map fun a => ((group a).length+1) * price h b).sum =
      ((L.flatMap group).length + L.length) * price h b := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.flatMap_cons,List.length_append,List.length_cons]
    rw [← add_mul]
    congr 1
    omega

/-- This bound exposes the two loop lengths and the polynomial work
per profile or ticket. Work done inside the callback is separate. -/
theorem countedFold_bound (visit : α → Branch h b → α) (init : α) :
    (countedFold h b visit init).2 ≤
      (2^(2*h+b)+1)*4 + ((schedule h b).length+2^(2*h+b)) * price h b := by
  have hcost := (outer h b).walk_bound (emit visit) init _ (emit_bound visit)
  rw [total_price,Index.order_length,outer_limit] at hcost
  rw [Nat.succ_mul]
  exact hcost

theorem price_exp (h b : ℕ) : price h b ≤ 2^(3*(h+b)+5) := by
  have hp : 16*(h+1)^3 ≤ 2^(3*(h+b)+4) := by
    have hu : h+1 ≤ 2^(h+b) := (Nat.le_add_right h b).trans_lt Nat.lt_two_pow_self
    rw [pow_add, mul_comm 3 (h+b), pow_mul, mul_comm _ (2^4)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3)
  have hs : 2*h+b+4 ≤ 2^(3*(h+b)+4) := by
    have ht : h+b+1 ≤ 2^(h+b) := Nat.lt_two_pow_self
    have hu : 2^(h+b+2) ≤ 2^(3*(h+b)+4) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add 2 (h+b) 2] at hu
    omega
  unfold price
  rw [show 3*(h+b)+5 = (3*(h+b)+4)+1 by omega,pow_succ 2 (3*(h+b)+4)]
  omega

/-- The leading coefficient of b log* h is the sharp one. -/
theorem countedFold_le (visit : α → Branch h b → α) (init : α) :
    (countedFold h b visit init).2 ≤ 2^(b*logStar h + 27*(h+b)+7) := by
  let B := b*logStar h + 24*(h+b)
  let C := 3*(h+b)+5
  have ho : 2^(2*h+b) ≤ 2^B := Nat.pow_le_pow_right (by decide) (by unfold B; omega)
  have hs : (schedule h b).length ≤ 2^B := schedule_sharp h b
  have h₁ : 1 ≤ 2^B := Nat.one_le_pow _ _ (by decide)
  have h₄ : 4 ≤ 2^C := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ C by unfold C; omega)
  refine (countedFold_bound visit init).trans
    ((Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add ho h₁) h₄)
      (Nat.mul_le_mul (Nat.add_le_add hs ho) (price_exp h b))).trans ?_)
  change (2^B + 2^B) * 2^C + (2^B + 2^B) * 2^C ≤ _
  rw [← two_mul,← two_mul,← mul_assoc,← pow_succ',← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold B C; omega)

end DFVS.RamTicket
