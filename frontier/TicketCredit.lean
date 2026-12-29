import TicketDigits
import MixedFeed

/-!
# Paying for the odometer by the subroutine transitions

Each visit to a nonempty prefix of the mixed-radix product incurs at
least one bind in a digit loop. This includes radices equal to one,
which can require many consecutive carries for a single ticket.
-/
namespace DFVS.Flat.TicketCredit
open RamTicket TicketDigits TicketCost Indexed
open private down from DFVS.RamTicketLoop
open private options_pos from DFVS.RamTicketInner

variable {A B α : Type} {h b w : ℕ}

/-- The sum over nonempty prefixes of the product of their radices. -/
def prefixes : List ℕ → ℕ
  | [] => 0
  | m :: R => (m+1)*(prefixes R+1)

theorem prefix_append (L R : List ℕ) :
    prefixes (L++R) = prefixes L + (Mixed.vectors L).length * prefixes R := by
  induction L with
  | nil => simp [prefixes,Mixed.vectors]
  | cons m L ih =>
    rw [List.cons_append,prefixes,ih,prefixes,Mixed.vectors,Mixed.length_rows]
    ring

theorem prefix_length (R : List ℕ) : R.length ≤ prefixes R := by
  induction R with
  | nil => exact le_rfl
  | cons m R ih =>
    rw [prefixes,List.length_cons]
    exact (Nat.succ_le_succ ih).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem ticks_le (R : List ℕ) : Mixed.ticks R ≤ 8*prefixes R + 1 := by
  induction R with
  | nil => exact le_rfl
  | cons m R ih =>
    rw [Mixed.ticks,prefixes,mul_left_comm 8]
    exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (by omega))

theorem cost_le (R : List ℕ) : MixedFeed.cost R ≤ 18*prefixes R + 7 := by
  have := ticks_le R
  have := prefix_length R
  unfold MixedFeed.cost Mixed.cost
  omega

private theorem expanded (f : α → B → Code α) (g : α → A → Code α) (m : A → List B)
    (k : ℕ)
    (hv : ∀ z t, (g z t).val = (m t).foldl (fun s u => (f s u).val) z)
    (ht : ∀ z t, body f z (m t) + k ≤ (g z t).time) (a : α) (L : List A) :
    body f a (L.flatMap m) + L.length*k ≤ body g a L := by
  induction L generalizing a with
  | nil => simp [body]
  | cons t L ih =>
    rw [List.flatMap_cons,body_append,body,hv,List.length_cons,Nat.succ_mul]
    have h := Nat.add_le_add (ht a t) (ih ((m t).foldl (fun s u => (f s u).val) a))
    omega

structure Paid {c : Index A} (u : Layout w c) (g : Gen A) : Prop where
  spec : Pays g c.order
  time : ∀ {α : Type} (f : α → A → Code α) (a : α),
    body f a c.order + prefixes u.maxima ≤ (g f a).time

namespace Paid
variable {c : Index A} {r : Index B} {u : Layout w c} {v : Layout w r}
  {g : Gen A} {z : Gen B}

theorem change (hg : Paid u g) (e : A ≃ B) :
    Paid (u.change e) (Gen.map g e) := by
  constructor
  · rw [Index.order_change]
    exact hg.spec.map e
  · intro α f a
    rw [Index.order_change,body_map]
    exact (Nat.add_le_add_right (body_step _ a _) _).trans (hg.time _ a)

theorem pair (hg : Paid u g) (hz : Paid v z) : Paid (u.pair v) (Gen.pair g z) := by
  constructor
  · rw [Index.order_pair]
    exact hg.spec.pair hz.spec
  · intro α f a
    let row (s : α) (x : A) := Gen.map z (fun y => (x,y)) f s
    have val (s : α) (x : A) := (hz.spec.map (fun y => (x,y))).val f s
    have fee (s : α) (x : A) :
        body f s (r.order.map (fun y => (x,y))) + prefixes v.maxima ≤ (row s x).time := by
      rw [body_map]
      exact (Nat.add_le_add_right (body_step _ s _) _).trans (hz.time _ s)
    have part := (expanded f row _ _ val fee a c.order).trans (body_step row a c.order)
    have main := hg.time (fun s t => .step fun _ => row s t) a
    rw [Index.order_pair]
    change _ + prefixes (u.maxima ++ v.maxima) ≤
      (g (fun s t => .step fun _ => row s t) a).time
    rw [prefix_append,← u.order,List.length_map]
    omega

theorem load (p : Code A) (k : {x // x = p.val} → Gen B)
    (hk : Paid v (k ⟨p.val,rfl⟩)) : Paid v (Gen.load p k) := by
  refine ⟨Pays.load p k hk.spec,?_⟩
  intro α f a
  have he : (attach p).val = ⟨p.val,rfl⟩ := Subtype.ext (val_attach p)
  rw [Gen.load,Code.time_bind,he]
  exact (hk.time f a).trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))

private theorem down_time {n : ℕ} (f : α → Fin n → Code α) (k : ℕ) (hk : k ≤ n) (a : α) :
    body f a (List.ofFn (fun i : Fin k => Fin.castLE hk i)).reverse + k ≤
      (down f k hk a).time := by
  induction k generalizing a with
  | zero => simp [body]
  | succ k ih =>
    rw [down,Code.time_bind,List.ofFn_succ' (n := k),List.concat_eq_append,List.reverse_append]
    have h := ih (Nat.le_of_succ_le hk) (f a ⟨k,hk⟩).val
    refine le_trans ?_ (Nat.succ_le_succ (Nat.add_le_add_left h _))
    exact le_of_eq (Nat.add_assoc _ _ _)

theorem digit (n : ℕ) (hn : 0 < n) (hf : Cslib.WordRAM.Fits w n) :
    Paid (Layout.digit n hn hf) (Gen.digit n) := by
  refine ⟨Pays.digit n,?_⟩
  intro α f a
  rw [Index.order,body_map]
  have he : prefixes (Layout.digit n hn hf).maxima = n := by
    simp only [Layout.digit,prefixes,zero_add,mul_one,Nat.sub_add_cancel hn]
  rw [he]
  exact down_time f n le_rfl a

theorem radix {n : ℕ} (p : Code ℕ) (hp : p.val = n) (hn : 0 < n)
    (hf : Cslib.WordRAM.Fits w n) :
    Paid (Layout.digit n hn hf) (Gen.radix p hp) := by
  subst n
  apply load
  exact digit _ _ _

theorem prepared {n : ℕ} (r : ℕ × ℕ) (he : r.1 = n) (p : Code ℕ) (hp : p.val = n)
    (hn : 0 < n) (hf : Cslib.WordRAM.Fits w n) :
    Paid (Layout.prepared r he hn hf) (Gen.radix p hp) := by
  subst n
  exact ⟨Pays.prepared r rfl p hp,(radix p hp hn hf).time⟩

section Tables
open Finset
variable {ι : Type} [LinearOrder ι] {T : ι → Type}
  {gens : ∀ i, Gen (T i)} {a : ∀ i, Index (T i)} {u : ∀ i, Layout w (a i)}

theorem cells (hu : ∀ i, Paid (u i) (gens i)) (L : List ι) (hk : L.Nodup) :
    Paid (Layout.cells u L hk) (Gen.cells gens L hk) := by
  induction L with
  | nil =>
    refine ⟨Pays.cells (fun i => (hu i).spec) _ _,?_⟩
    intro α f z
    exact Nat.le_succ _
  | cons i L ih =>
    exact ((hu i).pair (ih (List.nodup_cons.mp hk).2)).change
      (Index.addCell i L (List.nodup_cons.mp hk).1)

theorem table [Fintype ι] (hu : ∀ i, Paid (u i) (gens i)) (keys : Code (List ι))
    (hk : keys.val = (univ : Finset ι).sort (· ≤ ·)) :
    Paid (Layout.table u) (Gen.table gens keys hk) := by
  apply load
  have aux (K : List ι) (he : K = (univ : Finset ι).sort (· ≤ ·)) :
      Paid (Layout.table u) (Gen.map (Gen.cells gens K (he.symm ▸ sort_nodup _ _))
        (Index.allCells K (fun i => by rw [he]; simp))) := by
    subst K
    exact (cells hu _ (sort_nodup _ _)).change _
  exact aux _ hk

end Tables

variable {p : Profile h b} (d : RamTicket.Meta p)

theorem masks_paid : Paid (maskDigits p) d.maskLoops := by
  apply table
  exact fun _ => prepared _ _ _ _ _ _

theorem cuts_paid : Paid (cutDigits p) d.cutLoops := by
  apply table
  exact fun _ => radix _ _ _ _

open Finset in
theorem split_paid (i : ℕ) (hi : i < levels p.H) (a : ↥(starts p.H p.r (i+1))) :
    Paid (splitDigits p i hi a) (d.splitLoop i a) := by
  apply pair
  · exact prepared _ _ _ _ _ _
  · change Paid _ (Gen.table (fun _ => Gen.radix (periodAt (i+1)) (periodAt_val _))
      (finKeys (d.width i a) (d.width_val _ _)) (finKeys_val _ _))
    apply table
    exact fun _ => radix _ _ _ _

theorem plan_paid : Paid (planDigits p) d.planLoops := by
  apply table
  intro i
  apply table
  exact fun a => split_paid d i _ a

theorem loops : Paid (TicketDigits.layout p) d.loops :=
  (masks_paid d).pair ((cuts_paid d).pair (plan_paid d))

theorem tickets_paid (p : Profile h b) : Paid (TicketDigits.layout p) (tickets p) := by
  refine ⟨Pays.tickets_paid p,?_⟩
  intro α f a
  rw [tickets,Code.time_bind]
  exact ((loops (prepare p).val).time f a).trans
    ((Nat.le_add_left _ _).trans (Nat.le_succ _))

end Paid

open private fields batch batch_val countdown from DFVS.RamTicketProgram

/-- The parser and the accepted profile's preparation are indexed
calls. The two instructions on all codes read the acceptance bit. -/
def fee (x : Outer h b) :=
  (parser x).time + 2 + match (parseOuter x).1 with
    | none => 0
    | some p => (prepare p).time + MixedFeed.cost (TicketDigits.layout p).maxima

theorem batch_charge (f : α → Branch h b → Code α) (a : α) (x : Outer h b) :
    fee x + 32*body f a (group x) ≤ 32*(batch f a x).time := by
  simp only [batch,Code.time_bind,parser_val,group,fee]
  cases (parseOuter x).1
  · simp only [Code.time_pure,body]
    omega
  next p =>
    have hc := cost_le (TicketDigits.layout p).maxima
    have ht := (Paid.loops (prepare p).val).time (fun z t => f z ⟨p,t⟩) a
    simp only [tickets,Code.time_bind,body_map]
    omega

private def codes (h b k : ℕ) (hk : k ≤ (outer h b).limit) : List (Outer h b) :=
  (List.ofFn (fun i : Fin k => fields h b i.val (i.isLt.trans_le hk))).reverse

private theorem codes_succ (k : ℕ) (hk : k+1 ≤ (outer h b).limit) :
    codes h b (k+1) hk = fields h b k hk :: codes h b k (Nat.le_of_succ_le hk) := by
  rw [codes,List.ofFn_succ',List.concat_eq_append,List.reverse_append]
  rfl

open private fields_eq from DFVS.RamTicketProgram

private theorem codes_all (h b : ℕ) :
    codes h b (outer h b).limit le_rfl = (outer h b).order := by
  simp only [Index.order,List.map_reverse,List.map_ofFn,Function.comp_def,codes,fields_eq]

private theorem countdown_charge (f : α → Branch h b → Code α)
    (k : ℕ) (hk : k ≤ (outer h b).limit) (a : α) :
    43*k + ((codes h b k hk).map fee).sum +
      32*body f a ((codes h b k hk).flatMap group) ≤ 32*(countdown f k hk a).time := by
  induction k generalizing a with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [countdown,Code.time_step,Code.time_bind,codes_succ,List.map_cons,List.sum_cons,
      List.flatMap_cons,body_append,← batch_val]
    have hc := batch_charge f a (fields h b k hk)
    have ht := ih (Nat.le_of_succ_le hk) (batch f a (fields h b k hk)).val
    omega

theorem outer_le (h b : ℕ) :
    MixedFeed.cost (outerDigits h b).maxima ≤ 43*(outer h b).limit := by
  have ht := Mixed.cost_le (outerDigits h b).maxima
  rw [(outerDigits h b).length_vectors,outer_maxima] at ht
  have hn : 0 < (outer h b).limit := by rw [outer_limit]; exact Nat.pow_pos (by decide)
  rw [MixedFeed.cost,outer_maxima]
  simp only [List.length_cons,List.length_nil] at ht ⊢
  omega

/-- Controller charge. The per-branch callback itself is accounted for
separately and can depend on the accumulator from earlier visits. -/
def overhead (h b : ℕ) :=
  MixedFeed.cost (outerDigits h b).maxima + ((outer h b).order.map fee).sum

theorem paid (f : α → Branch h b → Code α) (a : α) :
    overhead h b + 32*body f a (schedule h b) ≤ 32*(program h b f a).time := by
  have he : power (2*h+b) = (outer h b).limit := (power_eq _).trans (outer_limit h b).symm
  have ht := countdown_charge f (outer h b).limit le_rfl a
  rw [codes_all] at ht
  have ho := outer_le h b
  rw [program,Code.time_step,overhead,schedule]
  simp only [he]
  omega

theorem overhead_le (f : α → Branch h b → Code α) (a : α) :
    overhead h b ≤ 32*((program h b f a).time - body f a (schedule h b)) := by
  have := paid f a
  omega

end DFVS.Flat.TicketCredit
