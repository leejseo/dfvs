import DFVS.Choices
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Mixed-radix counters for the choices of one profile

An index consists of a bound, a decoder and a count of decoder nodes.
Products use division and remainder. A function space is indexed by a
product over its argument positions, in increasing order. In particular
we never construct an array indexed by the collection of all functions.

The counter and the divisions use natural numbers. Bounds below control
the bit length. The node count measures the structural recursion of the
decoder, independently of how multiword arithmetic is implemented.
-/
namespace DFVS.RamTicket
open Finset

/-- Successive binomial coefficients. This uses one multiplication
and one exact division per new coefficient, even past the end of a row. -/
def binom (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 =>
    let x := binom n k
    (x.1 * (n-k) / (k+1), x.2 + 1)

theorem binom_eq (n k : ℕ) : binom n k = (n.choose k,k+1) := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    rw [binom,ih]
    simp only [← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem binom_numerator (n k : ℕ) : (binom n k).1 * (n-k) ≤ 2^(2*n) := by
  rw [binom_eq,two_mul,pow_add]
  exact Nat.mul_le_mul (Nat.choose_le_two_pow n k)
    ((Nat.sub_le _ _).trans Nat.lt_two_pow_self.le)

def radixOptions (d s : ℕ) : ℕ × ℕ :=
  let r := binom (2*(d+s)) s
  (min (8^(d+s)) (2^(d+s+1) * r.1), r.2)

theorem radixOptions_eq (d s : ℕ) : radixOptions d s = (cap d s,s+1) := by
  simp only [radixOptions,binom_eq,cap]

structure Index (A : Type) where
  limit : ℕ
  decode : Fin limit → A × ℕ
  nodes : ℕ
  setup : ℕ
  bij : Function.Bijective (fun i => (decode i).1)
  charge : ∀ i, (decode i).2 = nodes

namespace Index
variable {A B : Type}

theorem limit_eq (a : Index A) [Fintype A] : a.limit = Fintype.card A :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr (Equiv.ofBijective _ a.bij))

def digit (n : ℕ) : Index (Fin n) where
  limit := n
  decode i := (i,1)
  nodes := 1
  setup := 1
  bij := Function.bijective_id
  charge _ := rfl

/-- The proof transports the finite type without evaluating the reference
formula for the radix. Only the supplied computation runs. -/
def prepared {n : ℕ} (r : ℕ × ℕ) (hr : r.1 = n) : Index (Fin n) where
  limit := r.1
  decode i := (Fin.cast hr i,1)
  nodes := 1
  setup := r.2+1
  bij := by subst n; exact Function.bijective_id
  charge _ := rfl

def change (a : Index A) (e : A ≃ B) : Index B where
  limit := a.limit
  decode i :=
    let r := a.decode i
    (e r.1,r.2 + 1)
  nodes := a.nodes + 1
  setup := a.setup + 1
  bij := e.bijective.comp a.bij
  charge i := congrArg Nat.succ (a.charge i)

def pair (a : Index A) (b : Index B) : Index (A × B) where
  limit := a.limit * b.limit
  decode i :=
    let j := finProdFinEquiv.symm i
    let x := a.decode j.1
    let y := b.decode j.2
    ((x.1,y.1),x.2+y.2+1)
  nodes := a.nodes + b.nodes + 1
  setup := a.setup + b.setup + 1
  bij := by
    let e := (Equiv.ofBijective _ a.bij).prodCongr (Equiv.ofBijective _ b.bij)
    exact e.bijective.comp finProdFinEquiv.symm.bijective
  charge i := by simp only [a.charge,b.charge]

section Tables
variable {ι : Type} [LinearOrder ι] {T : ι → Type}

/-- The table is implemented by a chain of individual cells. -/
abbrev Table (T : ι → Type) (L : List ι) := (i : ι) → i ∈ L → T i

def nilTable (T : ι → Type) : Index (Table T []) where
  limit := 1
  decode _ := ((fun _ h => nomatch h), 1)
  nodes := 1
  setup := 1
  bij := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun t => ⟨0,?_⟩⟩
    funext i hi
    contradiction
  charge _ := rfl

def addCell (i : ι) (L : List ι) (h : i ∉ L) :
    T i × Table T L ≃ Table T (i :: L) where
  toFun x j hj :=
    if e : j = i then e.symm ▸ x.1 else x.2 j ((List.mem_cons.mp hj).resolve_left e)
  invFun t := (t i List.mem_cons_self,fun j hj => t j (List.mem_cons_of_mem _ hj))
  left_inv := by
    intro x
    refine Prod.ext ?_ ?_
    · simp
    · funext j hj
      simp only [dif_neg (show j ≠ i from fun e => h (e ▸ hj))]
  right_inv := by
    intro t
    funext j hj
    by_cases e : j = i
    · subst j
      simp
    · simp only [dif_neg e]

def cells (a : ∀ i, Index (T i)) :
    (L : List ι) → L.Nodup → Index (Table T L)
  | [], _ => nilTable T
  | i :: L, h =>
    let hs := List.nodup_cons.mp h
    ((a i).pair (cells a L hs.2)).change (addCell i L hs.1)

private theorem cells_bound (a : ∀ i, Index (T i)) (k : ℕ) (ha : ∀ i, (a i).nodes ≤ k)
    (L : List ι) (h : L.Nodup) : (cells a L h).nodes ≤ L.length * (k+2) + 1 := by
  induction L with
  | nil => simp [cells,nilTable]
  | cons i L ih =>
    have ht := ih (List.nodup_cons.mp h).2
    have hi := ha i
    simp only [cells,change,pair,List.length_cons,Nat.succ_mul]
    omega

private theorem cells_setup (a : ∀ i, Index (T i)) (k : ℕ) (ha : ∀ i, (a i).setup ≤ k)
    (L : List ι) (h : L.Nodup) : (cells a L h).setup ≤ L.length * (k+2) + 1 := by
  induction L with
  | nil => simp [cells,nilTable]
  | cons i L ih =>
    have ht := ih (List.nodup_cons.mp h).2
    have hi := ha i
    simp only [cells,change,pair,List.length_cons,Nat.succ_mul]
    omega

def allCells (L : List ι) (h : ∀ i, i ∈ L) : Table T L ≃ ((i : ι) → T i) where
  toFun t i := t i (h i)
  invFun f i _ := f i
  left_inv _ := rfl
  right_inv _ := rfl

/-- Only the positions of the table are listed. The entries may themselves
have mixed-radix indices. -/
def table [Fintype ι] (a : ∀ i, Index (T i)) : Index ((i : ι) → T i) :=
  let L := (univ : Finset ι).sort (· ≤ ·)
  (cells a L (sort_nodup _ _)).change (allCells L (fun i => (mem_sort _).mpr (mem_univ i)))

theorem table_bound [Fintype ι] (a : ∀ i, Index (T i)) (k : ℕ) (ha : ∀ i, (a i).nodes ≤ k) :
    (table a).nodes ≤ Fintype.card ι * (k+2) + 2 := by
  have h := cells_bound a k ha _ (sort_nodup univ (· ≤ ·))
  rw [length_sort,card_univ] at h
  exact Nat.succ_le_succ h

theorem table_setup [Fintype ι] (a : ∀ i, Index (T i)) (k : ℕ) (ha : ∀ i, (a i).setup ≤ k) :
    (table a).setup ≤ Fintype.card ι * (k+2) + 2 := by
  have h := cells_setup a k ha _ (sort_nodup univ (· ≤ ·))
  rw [length_sort,card_univ] at h
  exact Nat.succ_le_succ h

end Tables
end Index

variable {h b : ℕ} (p : Profile h b)

def masks : Index p.Masks :=
  Index.table fun i => Index.prepared (binom (p.count i) (p.count (i.val+1)))
    (by rw [binom_eq])

def cuts : Index p.Cuts :=
  Index.table fun j => Index.digit (4^(p.z j))

def options (i a : ℕ) : Index (Fin (p.optionsAt i a)) :=
  let r := if a = 1 then (1,0) else radixOptions (p.budgetAt i a) (p.sizeAt i a)
  Index.prepared r (by simp only [r,Profile.optionsAt,radixOptions_eq]; split <;> rfl)

def split (i a : ℕ) : Index (p.Split i a) :=
  (options p i a).pair
    (Index.table fun _ => Index.digit (period (i+1)))

def plan : Index p.Plan :=
  Index.table fun i => Index.table fun a => split p i a

/-- The decoder visits precisely the fields required by the given profile. -/
def ticket : Index p.Ticket := (masks p).pair ((cuts p).pair (plan p))

theorem ticket_limit : (ticket p).limit = Fintype.card p.Ticket :=
  Index.limit_eq _

theorem ticket_bound :
    2^(2*h+b) * (ticket p).limit ≤ 2^(b*logStar h + 24*(h+b)) := by
  rw [ticket_limit]
  exact p.ticket_bound

theorem level_bound : levels p.H ≤ h :=
  (levels_le_logStar _).trans ((logStar_le_self _).trans p.ht)

/-- The largest tower argument needed is the one reaching the root.
At that step its predecessor is strictly less than the height. -/
theorem period_bound {i : ℕ} (hi : i ≤ levels p.H) : period i ≤ 2^(2*h) := by
  cases i with
  | zero => exact Nat.one_le_pow _ _ (by decide)
  | succ i =>
    have ht : period i < p.H := lt_of_not_ge fun e => Nat.not_succ_le_self i (hi.trans (levels_le e))
    rw [period_succ]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ ((tower_le_period i).trans (ht.le.trans p.ht)))

theorem mask_size (i : ℕ) : p.count i ≤ h :=
  (anchor_antitone _ _ _ (Nat.zero_le i)).trans_eq
    ((anchor_zero _ _ _).trans p.sw)

theorem size_bound (i : ℕ) (a : ↥(starts p.H p.r (i+1))) : p.sizeAt i a ≤ h :=
  (single_le_sum (f := levelS p.H p.r p.w i) (fun _ _ => Nat.zero_le _) a.property).trans
    ((sum_levelS _ _ _ _).le.trans (mask_size p i))

theorem budget_bound (i : ℕ) (a : ↥(starts p.H p.r (i+1))) : p.budgetAt i a ≤ b :=
  (single_le_sum (f := levelD p.H p.r p.z i) (fun _ _ => Nat.zero_le _) a.property).trans
    ((sum_levelD _ _ _ _).le.trans p.sz)

theorem width_bound (j : ↥(Icc 1 p.H)) : p.z j ≤ b :=
  (single_le_sum (f := p.z) (fun _ _ => Nat.zero_le _) j.property).trans p.sz

theorem options_bound (i : ℕ) (a : ↥(starts p.H p.r (i+1))) :
    p.optionsAt i a ≤ 2^(3*(h+b)) := by
  unfold Profile.optionsAt
  split
  · exact Nat.one_le_pow _ _ (by decide)
  · rw [pow_mul]
    exact (min_le_left _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 8)
      ((Nat.add_le_add (budget_bound p i a) (size_bound p i a)).trans_eq (add_comm b h)))

private theorem starts_bound (i : ℕ) : Fintype.card ↥(starts p.H p.r i) ≤ h := by
  rw [Fintype.card_coe]
  exact (card_filter_le _ _).trans (by simpa using p.ht)

theorem split_nodes (i : ℕ) (a : ↥(starts p.H p.r (i+1))) :
    (split p i a).nodes ≤ h*3+4 := by
  have ht := Index.table_bound (fun _ : Fin (p.sizeAt i a) => Index.digit (period (i+1))) 1
    (fun _ => le_rfl)
  rw [Fintype.card_fin] at ht
  have hs := size_bound p i a
  simp only [split,options,Index.prepared,Index.pair,Index.digit] at ht ⊢
  omega

theorem plan_nodes :
    (plan p).nodes ≤ h * (h * (h*3+4+2)+2+2) + 2 := by
  refine (Index.table_bound _ (h * (h*3+4+2)+2) ?_).trans ?_
  · intro i
    refine (Index.table_bound _ (h*3+4) (split_nodes p i)).trans ?_
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (starts_bound p (i.val+1))) _
  · rw [Fintype.card_coe,card_range]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (level_bound p)) _

theorem masks_nodes : (masks p).nodes ≤ h*3+2 := by
  refine (Index.table_bound _ 1 (fun _ => le_rfl)).trans ?_
  rw [Fintype.card_coe,card_range]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (level_bound p))) _

theorem cuts_nodes : (cuts p).nodes ≤ h*3+2 := by
  refine (Index.table_bound _ 1 (fun _ => le_rfl)).trans ?_
  rw [Fintype.card_coe,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ p.ht) _

/-- A bound on decoding one ticket. Only the input positions are tabulated. -/
theorem ticket_nodes : (ticket p).nodes ≤ 16*(h+1)^3 := by
  have hm := masks_nodes p
  have hc := cuts_nodes p
  have hp := plan_nodes p
  simp only [ticket,Index.pair]
  ring_nf at hp ⊢
  omega

theorem split_setup (i : ℕ) (a : ↥(starts p.H p.r (i+1))) :
    (split p i a).setup ≤ h*4+5 := by
  have ht := Index.table_setup (fun _ : Fin (p.sizeAt i a) => Index.digit (period (i+1))) 1
    (fun _ => le_rfl)
  rw [Fintype.card_fin] at ht
  have hs := size_bound p i a
  simp only [split,options,Index.prepared,Index.pair,Index.digit,radixOptions_eq] at ht ⊢
  split <;> simp only <;> omega

theorem plan_setup :
    (plan p).setup ≤ h * (h * (h*4+5+2)+2+2) + 2 := by
  refine (Index.table_setup _ (h * (h*4+5+2)+2) ?_).trans ?_
  · intro i
    refine (Index.table_setup _ (h*4+5) (split_setup p i)).trans ?_
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (starts_bound p (i.val+1))) _
  · rw [Fintype.card_coe,card_range]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (level_bound p)) _

theorem masks_setup : (masks p).setup ≤ h*(h+2+2)+2 := by
  refine (Index.table_setup _ (h+2) ?_).trans ?_
  · intro i
    simp only [Index.prepared,binom_eq]
    exact Nat.succ_le_succ (Nat.succ_le_succ (mask_size _ _))
  rw [Fintype.card_coe,card_range]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (level_bound p))) _

theorem cuts_setup : (cuts p).setup ≤ h*3+2 := by
  refine (Index.table_setup _ 1 (fun _ => le_rfl)).trans ?_
  rw [Fintype.card_coe,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ p.ht) _

/-- Count index constructors and all binomial iterations during setup. -/
theorem ticket_setup : (ticket p).setup ≤ 16*(h+1)^3 := by
  have hm := masks_setup p
  have hc := cuts_setup p
  have hp := plan_setup p
  simp only [ticket,Index.pair]
  ring_nf at hp hm ⊢
  omega

theorem ticket_nodes_exp : (ticket p).nodes ≤ 2^(3*h+4) := by
  refine (ticket_nodes p).trans ?_
  have h₁ : h+1 ≤ 2^h := Nat.lt_two_pow_self
  rw [pow_add, mul_comm 3 h, pow_mul, mul_comm _ (2^4)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 3)

end DFVS.RamTicket
