import DFVS.RamTicketProgram

/-!
# Charging callbacks to the mixed-radix enumeration

The accumulator changes between visits, and the cost of a visit can
depend on its incoming value. We follow this value through all nested
loops, charging the time of each visit to the code that makes the call.
-/
open private block from DFVS.RamTicketProgram
local notation "ticketBlock" => block

namespace DFVS.Flat.TicketCost
open Indexed RamTicket
open private down down_val from DFVS.RamTicketLoop
open private fields batch batch_val countdown block_succ block_all from DFVS.RamTicketProgram

variable {α β A B : Type} {h b : ℕ}

/-- Sum the actual callback times, passing the result of each invocation
to the next callback in the indicated list order. -/
def body (f : α → β → Code α) : α → List β → ℕ
  | _, [] => 0
  | a, t :: ts => (f a t).time + body f (f a t).val ts

theorem body_append (f : α → β → Code α) (a : α) (L R : List β) :
    body f a (L ++ R) =
      body f a L + body f (L.foldl (fun s t => (f s t).val) a) R := by
  induction L generalizing a with
  | nil => simp [body]
  | cons t L ih => rw [List.cons_append,body,ih,body,List.foldl_cons,add_assoc]

theorem body_map (f : α → B → Code α) (a : α) (m : A → B) (L : List A) :
    body f a (L.map m) = body (fun z t => f z (m t)) a L := by
  induction L generalizing a with
  | nil => rfl
  | cons t L ih => simp only [List.map_cons,body,ih]

theorem body_step (f : α → A → Code α) (a : α) (L : List A) :
    body f a L ≤ body (fun z t => .step fun _ => f z t) a L := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons t L ih =>
    simp only [body,Code.val_step,Code.time_step]
    exact Nat.add_le_add (Nat.le_succ _) (ih _)

/-- One callback may itself enumerate a block of values. The result
of the entire block is the accumulator for the next outer iteration. -/
theorem body_flatMap (f : α → B → Code α) (g : α → A → Code α) (m : A → List B)
    (hv : ∀ z t, (g z t).val = (m t).foldl (fun s u => (f s u).val) z)
    (ht : ∀ z t, body f z (m t) ≤ (g z t).time) (a : α) (L : List A) :
    body f a (L.flatMap m) ≤ body g a L := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons t L ih =>
    rw [List.flatMap_cons,body_append,body,hv]
    exact Nat.add_le_add (ht a t) (ih _)

/-- The fold result and a lower bound for the cost of any callback. -/
structure Pays (g : Gen A) (L : List A) : Prop where
  val : ∀ {α : Type} (f : α → A → Code α) (a : α),
    (g f a).val = L.foldl (fun s t => (f s t).val) a
  time : ∀ {α : Type} (f : α → A → Code α) (a : α),
    body f a L ≤ (g f a).time

namespace Pays
variable {g : Gen A} {r : Gen B} {L : List A} {R : List B}

theorem map (hg : Pays g L) (m : A → B) : Pays (Gen.map g m) (L.map m) := by
  constructor
  · intro α f a
    simp only [Gen.map,hg.val,Code.val_step,List.foldl_map]
  · intro α f a
    rw [body_map]
    exact (body_step _ a L).trans (hg.time _ a)

theorem pair (hg : Pays g L) (hr : Pays r R) :
    Pays (Gen.pair g r) (L.flatMap (fun x => R.map (fun y => (x,y)))) := by
  constructor
  · intro α f a
    simp only [Gen.pair,hg.val,hr.val,Code.val_step,List.foldl_flatMap,List.foldl_map]
  · intro α f a
    let v := fun (z : α) (x : A) => Gen.map r (fun y => (x,y)) f z
    have hv (z : α) (x : A) := (hr.map (fun y => (x,y))).val f z
    have ht (z : α) (x : A) := (hr.map (fun y => (x,y))).time f z
    exact (body_flatMap f v _ hv ht a L).trans ((body_step v a L).trans (hg.time _ a))

theorem load (p : Code A) (k : {x // x = p.val} → Gen B)
    (hk : Pays (k ⟨p.val,rfl⟩) R) : Pays (Gen.load p k) R := by
  have he : (attach p).val = ⟨p.val,rfl⟩ := Subtype.ext (val_attach p)
  constructor
  · intro α f a
    rw [Gen.load,Code.val_bind,he]
    exact hk.val f a
  · intro α f a
    rw [Gen.load,Code.time_bind,he]
    exact (hk.time f a).trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))

private theorem down_paid {n : ℕ} (f : α → Fin n → Code α)
    (k : ℕ) (hk : k ≤ n) (a : α) :
    body f a (List.ofFn (fun i : Fin k => Fin.castLE hk i)).reverse ≤
      (down f k hk a).time := by
  induction k generalizing a with
  | zero => simp [body]
  | succ k ih =>
    rw [down,Code.time_bind,List.ofFn_succ' (n := k),List.concat_eq_append,List.reverse_append]
    change (f a ⟨k,hk⟩).time + body f (f a ⟨k,hk⟩).val _ ≤ _
    exact (Nat.add_le_add_left (ih (Nat.le_of_succ_le hk) _) _).trans (Nat.le_succ _)

theorem digit (n : ℕ) : Pays (Gen.digit n) (Index.digit n).order := by
  constructor
  · intro α f a
    rw [Gen.digit,down_val]
    simp only [Index.order,Index.digit,List.foldl_map]
    rfl
  · intro α f a
    rw [Index.order,body_map]
    exact down_paid f n le_rfl a

theorem radix {n : ℕ} (p : Code ℕ) (hp : p.val = n) :
    Pays (Gen.radix p hp) (Index.digit n).order := by
  subst n
  apply load
  exact digit _

theorem prepared {n : ℕ} (r : ℕ × ℕ) (he : r.1 = n) (p : Code ℕ) (hp : p.val = n) :
    Pays (Gen.radix p hp) (Index.prepared r he).order := by
  subst n
  exact radix p hp

section Tables
open Finset
variable {ι : Type} [LinearOrder ι] {T : ι → Type}
  {u : ∀ i, Gen (T i)} {e : ∀ i, Index (T i)}

theorem cells (hu : ∀ i, Pays (u i) (e i).order) (K : List ι) (hk : K.Nodup) :
    Pays (Gen.cells u K hk) (Index.cells e K hk).order := by
  induction K with
  | nil =>
    have he : (Index.cells e [] hk).order =
        [show Index.Table T [] from fun _ h => nomatch h] := rfl
    rw [he]
    constructor
    · intro α f a
      rfl
    · intro α f a
      simp only [Gen.cells,body,add_zero,Code.time_step]
      exact Nat.le_succ _
  | cons i K ih =>
    rw [Index.cells,Index.order_change,Index.order_pair]
    exact ((hu i).pair (ih (List.nodup_cons.mp hk).2)).map
      (Index.addCell i K (List.nodup_cons.mp hk).1)

theorem table [Fintype ι] (hu : ∀ i, Pays (u i) (e i).order) (keys : Code (List ι))
    (hk : keys.val = (univ : Finset ι).sort (· ≤ ·)) :
    Pays (Gen.table u keys hk) (Index.table e).order := by
  apply load
  have aux (K : List ι) (he : K = (univ : Finset ι).sort (· ≤ ·)) :
      Pays (Gen.map (Gen.cells u K (he.symm ▸ sort_nodup _ _))
        (Index.allCells K (fun i => by rw [he]; simp))) (Index.table e).order := by
    subst K
    rw [Index.table,Index.order_change]
    exact (cells hu _ (sort_nodup _ _)).map _
  exact aux _ hk

end Tables

variable {p : Profile h b} (d : RamTicket.Meta p)

theorem masks_paid : Pays d.maskLoops (masks p).order := by
  apply table
  exact fun _ => prepared _ _ _ _

theorem cuts_paid : Pays d.cutLoops (cuts p).order := by
  apply table
  exact fun _ => radix _ _

theorem split_paid (i a : ℕ) : Pays (d.splitLoop i a) (RamTicket.split p i a).order := by
  rw [RamTicket.split,Index.order_pair]
  apply pair
  · unfold options
    exact prepared _ _ _ _
  · change Pays (Gen.table (fun _ => Gen.radix (periodAt (i+1)) (periodAt_val _))
      (finKeys (d.width i a) (d.width_val _ _)) (finKeys_val _ _)) _
    apply table
    exact fun _ => radix _ _

theorem plan_paid : Pays d.planLoops (plan p).order := by
  apply table
  intro i
  apply table
  exact fun a => split_paid d i a

theorem loops : Pays d.loops (ticket p).order := by
  rw [ticket,Index.order_pair,Index.order_pair]
  exact (masks_paid d).pair ((cuts_paid d).pair (plan_paid d))

theorem tickets_paid (p : Profile h b) : Pays (tickets p) (ticket p).order := by
  constructor
  · exact (tickets_spec p).val
  · intro α f a
    rw [tickets,Code.time_bind]
    exact ((loops (prepare p).val).time f a).trans
      ((Nat.le_add_left _ _).trans (Nat.le_succ _))

end Pays

theorem batch_paid (f : α → Branch h b → Code α) (a : α) (x : Outer h b) :
    body f a (group x) ≤ (batch f a x).time := by
  simp only [batch,Code.time_bind,parser_val,group]
  cases (parseOuter x).1
  · exact Nat.zero_le _
  next p =>
    rw [body_map]
    exact ((Pays.tickets_paid p).time (fun z t => f z ⟨p,t⟩) a).trans
      ((Nat.le_add_left _ _).trans (Nat.le_succ _))

theorem countdown_paid (f : α → Branch h b → Code α)
    (k : ℕ) (hk : k ≤ (outer h b).limit) (a : α) :
    body f a (ticketBlock h b k hk) ≤ (countdown f k hk a).time := by
  induction k generalizing a with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [countdown,Code.time_step,Code.time_bind,block_succ,body_append,← batch_val]
    exact (Nat.add_le_add (batch_paid f a _) (ih (Nat.le_of_succ_le hk) _)).trans
      (Nat.le_add_right _ 2)

/-- The generator pays for every actual visit in schedule order.
There is no uniform bound on callback costs in this statement. -/
theorem paid (f : α → Branch h b → Code α) (a : α) :
    body f a (schedule h b) ≤ (program h b f a).time := by
  have he : power (2*h+b) = (outer h b).limit := (power_eq _).trans (outer_limit h b).symm
  rw [program,Code.time_step,← block_all]
  simp only [he]
  exact (countdown_paid f _ le_rfl a).trans (Nat.le_succ _)

end DFVS.Flat.TicketCost
