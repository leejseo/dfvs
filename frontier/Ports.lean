import InitControl
import Keys
import Store
import Merge

/-!
# The work charged at the two recursive ports

We substitute the instruction bounds of Induce and Merge at every occurrence.
The split and restoration terms still count indexed steps. Input layouts at
an invocation, including the transfer of the child answers, are part of its
contract. These statements do not implement that transfer.
-/
namespace DFVS.Flat.Ports

open Cslib.WordRAM Indexed.RecControl
variable {V R : Type}

section Layout
open Induce
variable [Fintype V] [DecidableEq V] {key : V → ℕ} {q b : ℕ}
  {d : Indexed.Data V} {p : Indexed.Division V} {M : Mem}

/-- Conditions upon return from the recursive calls. The child answer banks
may be sparse. No requirement is made on the scratch or the child records. -/
structure Replies (N P : Mem) (b : ℕ) (key : V → ℕ) (d : Indexed.Data V)
    (p : Indexed.Division V) (l : Indexed.Mask ↥(Indexed.read p.A))
    (r : Indexed.Mask ↥(Indexed.read p.B)) : Prop where
  parent : ∀ z, z < 3*b ∨ (8*b ≤ z ∧ z < 8*b+(pack key d).length) → P z = N z
  left : Marks P (childKey key p.A) l (3*b) (8*b)
  right : Marks P (childKey key p.B) r (4*b) (8*b)

omit [DecidableEq V] in
theorem replies_exist (hd : d.Valid) (hk : ∀ v, key v < b) (hi : Function.Injective key)
    (N : Mem) (p : Indexed.Division V) (l : Indexed.Mask ↥(Indexed.read p.A))
    (r : Indexed.Mask ↥(Indexed.read p.B)) :
    ∃ P, Replies N P b key d p l r := by
  let x := Store.bits (d.induce p.A).val.vs (childKey key p.A) l
  let y := Store.bits (d.induce p.B).val.vs (childKey key p.B) r
  let P := fun z => if 3*b ≤ z ∧ z < 4*b then x (z-3*b)
    else if 4*b ≤ z ∧ z < 5*b then y (z-4*b) else N z
  refine ⟨P,?_,⟨fun v => by unfold childKey; have := hk v.val; omega,?_⟩,
      ⟨fun v => by unfold childKey; have := hk v.val; omega,?_⟩⟩
  · intro z hz
    simp only [P,if_neg (show ¬(3*b ≤ z ∧ z < 4*b) by omega),
      if_neg (show ¬(4*b ≤ z ∧ z < 5*b) by omega)]
  · intro v
    have h : childKey key p.A v < b := hk _
    unfold P
    rw [if_pos (by omega),Nat.add_sub_cancel]
    exact Store.at_key (hd.induce _) (injective hi _) _ _
  · intro v
    have h : childKey key p.B v < b := hk _
    unfold P
    rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
    exact Store.at_key (hd.induce _) (injective hi _) _ _

theorem together (hd : d.Valid) (hk : ∀ v, key v < b) (hi : Function.Injective key)
    (hq : d.vol ≤ q) (hb : b ≤ q) (h : Store.Parent M b key d p) :
    let j := 8*b+(pack key d).length
    let w := Store.width q
    ∃ T N, Produces w M T key d p.A (8*b) j 0 ∧
      Produces w T N key d p.B (8*b) (j+(result key d p.A).length) b ∧
      Writes M j (result key d p.A ++ result key d p.B) N ∧
      ∀ P l r, Replies N P b key d p l r →
        ∃ U, Merge.Merged w P U key d p l r b (8*b) ∧ Store.Parent U b key d p := by
  obtain ⟨T,N,ha,hb',hout,hN⟩ := Store.fork h hk hq hb
  refine ⟨T,N,ha,hb',hout,?_⟩
  intro P l r hr
  have hP := hN.frame hk hr.parent
  have hw := Store.capacity hq hb key
  rw [length_pack] at hw
  obtain ⟨U,hU⟩ := Merge.merge hd hk hi le_rfl (hw.of_le (by omega))
    hP.graph hP.a hP.b hP.s hr.left hr.right
  exact ⟨U,hU,hP.frame hk (fun z hz => hU.frame z (by omega))⟩
/-- This contract allows arbitrary contents of unused cells. -/
def Local (q b : ℕ) (key : V → ℕ) (d : Indexed.Data V) (p : Indexed.Division V) : Prop :=
  let w := Store.width q
  let j := 8*b+(pack key d).length
  (∃ M, Store.Parent M b key d p ∧ ∀ z, Fits w (M z)) ∧
  ∀ M, Store.Parent M b key d p →
    ∃ T N, Produces w M T key d p.A (8*b) j 0 ∧
      Produces w T N key d p.B (8*b) (j+(result key d p.A).length) b ∧
      Writes M j (result key d p.A ++ result key d p.B) N ∧
      ∀ l r, (∃ P, Replies N P b key d p l r) ∧
        ∀ P, Replies N P b key d p l r →
          ∃ U, Merge.Merged w P U key d p l r b (8*b) ∧ Store.Parent U b key d p

theorem local_spec (hd : d.Valid) (hn : Keys.Names key b) (hq : d.vol ≤ q)
    (hb : b ≤ q) (p : Indexed.Division V) : Local q b key d p := by
  have hw : Fits (Store.width q) (b+1) := by
    unfold Indexed.Data.vol at hq
    have ht : q < 2^(q.log2+1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    rw [Fits,Store.width,show q.log2+5 = q.log2+1+4 by omega,pow_add]
    omega
  refine ⟨⟨_,Store.realizes hd hn.inj hn.lt p,Store.image_fits hn.lt d p hw⟩,?_⟩
  intro M hM
  obtain ⟨T,N,h₁,h₂,h₃,h₄⟩ := together hd hn.lt hn.inj hq hb hM
  exact ⟨T,N,h₁,h₂,h₃,fun l r => ⟨replies_exist hd hn.lt hn.inj N p l r,
    fun P => h₄ P l r⟩⟩
end Layout

/-- The same register width and key capacity apply at every entered node.
The actual split plan is one possible choice of p. -/
theorem all_entries {n i : ℕ} (u : Indexed.RecControl.Task (Fin n))
    {t : Indexed.RecControl.Task V} {s : Stack (Fin n) V}
    (he : tick^[i] (start u) = .enter t s) (p : Indexed.Division V) :
    @Local V t.ty t.eq u.d.vol n (Keys.key Fin.val s) t.d p := by
  let _ := t.ty
  let _ := t.eq
  have hc := Keys.current u ⟨fun _ _ h => Fin.ext h,fun v => v.isLt⟩ he
  have hn : u.d.vs.length = n := u.hd.verts.length.trans (Fintype.card_fin _)
  exact local_spec t.hd hc.names hc.volume (by unfold Indexed.Data.vol; omega) p

/-- Work at a split port, including the two scans on success. -/
def splitPrice (t : Indexed.RecControl.Task V) :=
  if t.fuel = 0 then 0
  else if t.d.vs.isEmpty then 0
  else match t.split.val with
    | none => t.split.time
    | some _ => t.split.time + 32*t.d.vol

theorem split_le (t : Indexed.RecControl.Task V) : splitPrice t ≤ 8*t.prep := by
  let _ := t.ty
  unfold splitPrice Indexed.RecControl.Task.prep
  split
  · omega
  split
  · omega
  cases hx : t.split.val with
  | none => simp only; omega
  | some p =>
    have bound (a : Indexed.Mask V) : 16*t.d.vol ≤ 8*(t.induce a).time := by
      rw [Indexed.RecControl.Task.induce,(Indexed.Code.certify_spec _ _ _).2]
      exact Induce.indexed_time _ _
    have h := bound p.A
    have j := bound p.B
    simp only
    omega

def joinPrice (p : Parent V) (a : Answer p.L) (b : Answer p.R) :=
  let _ := p.task.ty
  let _ := p.task.eq
  Merge.charge p.task.d Indexed.oracleFree p.task.k p.plan a b

theorem join_le (p : Parent V) (a : Answer p.L) (b : Answer p.R) :
    joinPrice p a b ≤ 4*(p.join a b).time := by
  let _ := p.task.ty
  let _ := p.task.eq
  exact Merge.charge_le p.task.d Indexed.oracleFree p.task.k p.plan a b

def returning : {V : Type} → Stack R V → Answer V → ℕ
  | _, .base, _ => 0
  | _, .left .., _ => 0
  | _, .right p a _, b => joinPrice p a b

def price : Machine R → ℕ
  | .enter t _ => splitPrice t
  | .ret b s => returning s b
  | _ => 0

theorem price_le (m : Machine R) : price m ≤ 8*primitive m := by
  cases m with
  | enter t _ => exact split_le t
  | done => exact Nat.zero_le _
  | ret y s =>
    cases s with
    | base | left => exact Nat.zero_le _
    | right p a _ => exact (join_le p a y).trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8))

theorem bill_le (m : Machine R) (i : ℕ) : bill price i m ≤ 8*bill primitive i m := by
  induction i generalizing m with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [bill,bill,Nat.mul_add]
    exact Nat.add_le_add (price_le _) (ih _)

/-- The controller includes its final halt. For the header initialization
use its larger path length, twelve instructions. -/
def total (t : Indexed.RecControl.Task R) :=
  12 + Control.instructions t + bill price (Indexed.RecControl.steps t) (start t)

theorem total_le (t : Indexed.RecControl.Task R) : total t ≤ 16*t.search.time + 14 := by
  have hp := bill_le (start t) (Indexed.RecControl.steps t)
  have hc := Control.total_bound (start t) (Indexed.RecControl.steps t)
  change bill Control.cycles _ (start t) ≤ 16*bill control _ (start t) + 1 at hc
  simp only [total,Control.instructions,← exact_count]
  omega

theorem root_bound [Fintype V] [DecidableEq V] (d : Indexed.Data V) (hd : d.Valid) (k : ℕ) :
    total (root d hd k) ≤ 16 * (2^(k*logStar k+263*(k+1))*d.vol) := by
  have hw := (solve_spec d hd k).2.1
  rw [work,exact_count,prelude_eq] at hw
  have h := total_le (root d hd k)
  omega

theorem clipped {n : ℕ} {es : List (Fin n × Fin n)} (he : es.Nodup) (k : ℕ) :
    let b := min k n
    let t := InitControl.task he k
    Compression.Minimum (InitControl.graph es).rel k
      ⟨t.search.val.map Indexed.read,total t⟩ ∧
      total t ≤ 16*(2^(b*logStar b+263*(b+1))*(n+es.length+1)) := by
  have h := root_bound (InitControl.graph es) (InitControl.valid he) (min k n)
  refine ⟨(InitControl.spec he k).1,?_⟩
  simpa only [InitControl.task,Indexed.Data.vol,InitControl.graph,List.length_finRange] using h

end DFVS.Flat.Ports
