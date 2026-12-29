import TicketCredit

/-!
# Producing the maximum words in an indexed pass

Use the same key lists and radix routines as the generator. The cost
of producing the stream is bounded by the non-callback transitions of
one invocation of that generator. The code carries a suffix to avoid
list concatenation.
-/
namespace DFVS.Flat.TicketSupply
open RamTicket TicketDigits TicketCost Indexed
open private down from DFVS.RamTicketLoop
open private expanded from TicketCredit

variable {A B α : Type} {h b w : ℕ}

abbrev Writer := List ℕ → Code (List ℕ)

def digit (p : Code ℕ) : Writer := fun tail => do
  let n ← p
  .step fun _ => .ret ((n-1)::tail)

def pair (u v : Writer) : Writer := fun tail => do
  let ys ← v tail
  u ys

def cells (u : A → Writer) : List A → Writer
  | [] => fun tail => .ret tail
  | x :: xs => pair (u x) (cells u xs)

def table (u : A → Writer) (keys : Code (List A)) : Writer := fun tail => do
  let ks ← keys
  cells u ks tail

structure Builds {c : Index A} (l : Layout w c) (g : Gen A) (u : Writer) : Prop where
  spec : Pays g c.order
  val : ∀ tail, (u tail).val = l.maxima ++ tail
  time : ∀ {α : Type} (f : α → A → Code α) (a : α) (tail : List ℕ),
    body f a c.order + (u tail).time ≤ (g f a).time

namespace Builds
variable {c : Index A} {r : Index B} {l : Layout w c} {k : Layout w r}
  {g : Gen A} {z : Gen B} {u v : Writer}

theorem change (hg : Builds l g u) (e : A ≃ B) :
    Builds (l.change e) (Gen.map g e) u := by
  constructor
  · rw [Index.order_change]
    exact hg.spec.map e
  · exact hg.val
  · intro α f a tail
    rw [Index.order_change,body_map]
    exact (Nat.add_le_add_right (body_step _ a _) _).trans (hg.time _ a tail)

theorem combine (hg : Builds l g u) (hz : Builds k z v) :
    Builds (l.pair k) (Gen.pair g z) (pair u v) := by
  constructor
  · rw [Index.order_pair]
    exact hg.spec.pair hz.spec
  · intro tail
    rw [pair,Code.val_bind,hg.val,hz.val]
    exact (List.append_assoc ..).symm
  · intro α f a tail
    let row (s : α) (x : A) : Code α := .step fun _ => Gen.map z (fun y => (x,y)) f s
    have val (s : α) (x : A) : (row s x).val =
        (r.order.map (fun y => (x,y))).foldl (fun z t => (f z t).val) s :=
      (hz.spec.map (fun y => (x,y))).val f s
    have fee (s : α) (x : A) :
        body f s (r.order.map (fun y => (x,y))) + ((v tail).time + 1) ≤ (row s x).time := by
      rw [body_map,← add_assoc]
      exact Nat.succ_le_succ ((Nat.add_le_add_right (body_step _ s _) _).trans
        (hz.time _ s tail))
    have pos : 0 < c.order.length := by
      rw [← List.length_map (f := l.encode),l.order]
      exact Mixed.length_pos _
    have part := expanded f row _ _ val fee a c.order
    have one := Nat.le_mul_of_pos_left ((v tail).time+1) pos
    have main := hg.time row a (v tail).val
    rw [Index.order_pair,pair,Code.time_bind]
    change _ ≤ (g row a).time
    omega

private theorem down_run {n : ℕ} (f : α → Fin n → Code α) (k : ℕ) (hk : k ≤ n) (a : α) :
    (down f k hk a).time =
      body f a (List.ofFn (fun i : Fin k => Fin.castLE hk i)).reverse + k + 1 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [down,Code.time_bind,List.ofFn_succ' (n := k),List.concat_eq_append,List.reverse_append,ih]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      body,add_assoc]
    rfl

theorem radix {n : ℕ} (p : Code ℕ) (hp : p.val = n) (hn : 0 < n)
    (hf : Cslib.WordRAM.Fits w n) :
    Builds (Layout.digit n hn hf) (Gen.radix p hp) (digit p) := by
  refine ⟨Pays.radix p hp,?_,?_⟩
  · intro tail
    rw [digit,Code.val_bind,Code.val_step,Code.val_ret,hp]
    rfl
  intro α f a tail
  have he : (RamTicket.attach p).val = ⟨p.val,rfl⟩ := Subtype.ext (val_attach p)
  rw [Gen.radix,Gen.load,Code.time_bind,he,time_attach,digit,Code.time_bind,
    Code.time_step,Code.time_ret,Index.order,body_map]
  subst n
  have eq := down_run f p.val le_rfl a
  change body f a (List.ofFn (fun i : Fin p.val => Fin.castLE le_rfl i)).reverse +
    (p.time + (1 + 1) + 1) ≤ p.time + (down f p.val le_rfl a).time + 1
  omega

theorem prepared {n : ℕ} (r : ℕ × ℕ) (he : r.1 = n) (p : Code ℕ) (hp : p.val = n)
    (hn : 0 < n) (hf : Cslib.WordRAM.Fits w n) :
    Builds (Layout.prepared r he hn hf) (Gen.radix p hp) (digit p) := by
  subst n
  have h := radix p hp hn hf
  exact ⟨Pays.prepared r rfl p hp,h.val,h.time⟩

section Tables
open Finset
variable {ι : Type} [LinearOrder ι] {T : ι → Type}
  {gens : ∀ i, Gen (T i)} {a : ∀ i, Index (T i)} {q : ∀ i, Layout w (a i)}
  {us : ι → Writer}

theorem onCells (hu : ∀ i, Builds (q i) (gens i) (us i)) (L : List ι) (hk : L.Nodup) :
    Builds (Layout.cells q L hk) (Gen.cells gens L hk) (cells us L) := by
  induction L with
  | nil =>
    refine ⟨Pays.cells (fun i => (hu i).spec) _ _,fun _ => rfl,?_⟩
    intro α f z tail
    exact le_rfl
  | cons i L ih =>
    exact ((hu i).combine (ih (List.nodup_cons.mp hk).2)).change
      (Index.addCell i L (List.nodup_cons.mp hk).1)

theorem onTable [Fintype ι] (hu : ∀ i, Builds (q i) (gens i) (us i)) (keys : Code (List ι))
    (hk : keys.val = (univ : Finset ι).sort (· ≤ ·)) :
    Builds (Layout.table q) (Gen.table gens keys hk) (table us keys) := by
  have aux (K : List ι) (he : K = (univ : Finset ι).sort (· ≤ ·)) :
      Builds (Layout.table q) (Gen.map (Gen.cells gens K (he.symm ▸ sort_nodup _ _))
        (Index.allCells K (fun i => by rw [he]; simp))) (cells us K) := by
    subst K
    exact (onCells hu _ (sort_nodup _ _)).change _
  have a := aux _ hk
  refine ⟨Pays.table (fun i => (hu i).spec) keys hk,a.val,?_⟩
  intro α f z tail
  have he : (RamTicket.attach keys).val = ⟨keys.val,rfl⟩ := Subtype.ext (val_attach keys)
  rw [Gen.table,Gen.load,Code.time_bind,he,time_attach,table,Code.time_bind]
  rw [← add_assoc,← add_assoc,add_comm (body f z _) keys.time,add_assoc keys.time (body f z _) _]
  exact Nat.succ_le_succ (Nat.add_le_add_left (a.time f z tail) _)

end Tables
end Builds

variable {p : Profile h b} (d : RamTicket.Meta p)
open Finset

def masksRow : Writer :=
  table (fun i : ↥(range (levels p.H - 1)) => digit (d.maskRadix i))
    (fromZero (d.L-1) (congrArg (· - 1) d.levels_eq))

def cutsRow : Writer := table (fun j : ↥(Icc 1 p.H) => digit (d.cutRadix j)) (fromOne p.H)

def splitRow (i a : ℕ) : Writer :=
  pair (digit (d.optionRadix i a)) (table (fun _ => digit (periodAt (i+1)))
    (finKeys (d.width i a) (d.width_val _ _)))

def planRow : Writer :=
  table (fun i : ↥(range (levels p.H)) =>
    table (fun a : ↥(starts p.H p.r (i+1)) => splitRow d i a) (d.rowKeys (i+1)))
    (fromZero d.L d.levels_eq)

def row : Writer := pair (masksRow d) (pair (cutsRow d) (planRow d))

theorem build_masks : Builds (maskDigits p) d.maskLoops (masksRow d) := by
  apply Builds.onTable
  exact fun _ => Builds.prepared _ _ _ _ _ _

theorem build_cuts : Builds (cutDigits p) d.cutLoops (cutsRow d) := by
  apply Builds.onTable
  exact fun _ => Builds.radix _ _ _ _

theorem build_split (i : ℕ) (hi : i < levels p.H) (a : ↥(starts p.H p.r (i+1))) :
    Builds (splitDigits p i hi a) (d.splitLoop i a) (splitRow d i a) := by
  apply Builds.combine
  · exact Builds.prepared _ _ _ _ _ _
  · change Builds _ (Gen.table (fun _ => Gen.radix (periodAt (i+1)) (periodAt_val _))
      (finKeys (d.width i a) (d.width_val _ _)) (finKeys_val _ _)) _
    apply Builds.onTable
    exact fun _ => Builds.radix _ _ _ _

theorem build_plan : Builds (planDigits p) d.planLoops (planRow d) := by
  apply Builds.onTable
  intro i
  apply Builds.onTable
  exact fun a => build_split d i _ a

theorem build : Builds (TicketDigits.layout p) d.loops (row d) :=
  (build_masks d).combine ((build_cuts d).combine (build_plan d))

def supply (p : Profile h b) : Code (List ℕ) := do
  let d ← prepare p
  row d []

theorem supply_val (p : Profile h b) :
    (supply p).val = (TicketDigits.layout p).maxima := by
  rw [supply,Code.val_bind,(build _).val,List.append_nil]

theorem supply_time (p : Profile h b) (f : α → p.Ticket → Code α) (a : α) :
    (supply p).time + body f a (ticket p).order ≤ (tickets p f a).time := by
  rw [supply,Code.time_bind,tickets,Code.time_bind]
  have := (build (prepare p).val).time f a []
  omega

open private fields batch batch_val countdown from DFVS.RamTicketProgram
open private codes codes_all codes_succ from TicketCredit

/-- The cost of producing the inputs at a single outer port. -/
def inputTime (x : Outer h b) :=
  (parser x).time + match (parser x).val with
    | none => 0
    | some p => (supply p).time

private theorem one (f : α → Branch h b → Code α) (a : α) (x : Outer h b) :
    inputTime x + body f a (group x) ≤ (batch f a x).time := by
  simp only [batch,Code.time_bind,group,inputTime,← parser_val]
  cases (parser x).val
  · simp only [body,Code.time_pure]; omega
  next p =>
    simp only [body_map]
    have hh := supply_time p (fun z t => f z ⟨p,t⟩) a
    omega

private theorem all_codes (f : α → Branch h b → Code α)
    (k : ℕ) (hk : k ≤ (outer h b).limit) (a : α) :
    2*k + ((codes h b k hk).map inputTime).sum +
      body f a ((codes h b k hk).flatMap group) ≤ (countdown f k hk a).time := by
  induction k generalizing a with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [countdown,Code.time_step,Code.time_bind,codes_succ,List.map_cons,List.sum_cons,
      List.flatMap_cons,body_append,← batch_val]
    have hc := one f a (fields h b k hk)
    have ht := ih (Nat.le_of_succ_le hk) (batch f a (fields h b k hk)).val
    omega

def setup (h b : ℕ) := 2 + ((outer h b).order.map inputTime).sum

theorem setup_paid (f : α → Branch h b → Code α) (a : α) :
    setup h b + body f a (schedule h b) ≤ (program h b f a).time := by
  have he : power (2*h+b) = (outer h b).limit := (power_eq _).trans (outer_limit h b).symm
  have ht := all_codes f (outer h b).limit le_rfl a
  rw [codes_all] at ht
  have hn : 0 < (outer h b).limit := by rw [outer_limit]; exact Nat.pow_pos (by decide)
  rw [program,Code.time_step,setup,schedule]
  simp only [he]
  omega

end DFVS.Flat.TicketSupply
