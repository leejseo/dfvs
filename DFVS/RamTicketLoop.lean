import DFVS.RamTicket
import DFVS.RamProgram

/-!
# Nested calls for enumerating a product of digits

The program for a product runs its second loop once per value of its
first loop. Only a single digit counter is needed at each nesting level.
The order agrees with the mixed-radix decoder. No code path needs the
product of all radices or the list used to specify the order.
-/
namespace DFVS.RamTicket
open Indexed Finset

variable {A B α : Type}

/-- Keep the result of a subroutine with its proof of correctness.
Proof transport never inspects the program's mathematical value. -/
def attach : ∀ {A : Type} (p : Code A), Code {x // x = p.val}
  | _, .ret x => .ret ⟨x,rfl⟩
  | _, .step f => .step fun _ => attach (f ())
  | _, .call p f => .call (attach p) fun x =>
    cast (by rw [x.property]; rfl : Code {v // v = (f x.val).val} =
      Code {v // v = (Code.call p f).val}) (attach (f x.val))

@[simp] theorem val_attach (p : Code A) : (attach p).val.val = p.val := (attach p).val.property

@[simp] theorem time_attach (p : Code A) : (attach p).time = p.time := by
  induction p with
  | ret x => rfl
  | step f ih => exact congrArg Nat.succ (ih ())
  | call p f ih j =>
    have h : (attach p).eval.1 = ⟨p.val,rfl⟩ := Subtype.ext (val_attach p)
    rw [attach]
    change (attach p).time + _ + 1 = p.time + (f p.val).time + 1
    rw [ih,h]
    exact congrArg (fun n => p.time + n + 1) (j _)

/-- The list of a product is in row-major order with both digits descending. -/
theorem Index.order_pair (a : Index A) (b : Index B) :
    (a.pair b).order = a.order.flatMap fun x => b.order.map (fun y => (x,y)) := by
  have h (m n : ℕ) :
      (List.ofFn (fun i : Fin (m*n) => i)).reverse =
      (List.ofFn (fun i : Fin m => i)).reverse.flatMap fun i =>
        (List.ofFn (fun j : Fin n => j)).reverse.map fun j => finProdFinEquiv (i,j) := by
    rw [List.ofFn_mul,List.flatten_eq_flatMap,List.reverse_flatMap]
    have he (i : Fin m) (j : Fin n) (h : i.val*n+j.val < m*n) :
        (⟨i.val*n+j.val,h⟩ : Fin (m*n)) = finProdFinEquiv (i,j) :=
      Fin.ext (by change i.val*n+j.val = j.val + n*i.val; rw [mul_comm,add_comm])
    simp_rw [he]
    have hmap : (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => finProdFinEquiv (i,j)) =
        (List.ofFn (fun i : Fin m => i)).map (fun i => List.ofFn fun j : Fin n => finProdFinEquiv (i,j)) := by
      rw [List.map_ofFn]; rfl
    rw [hmap, ← List.map_reverse,List.flatMap_map]
    simp only [List.map_reverse,List.map_ofFn,Function.comp_def,id_eq]
  simp only [Index.order,Index.pair,h,List.map_flatMap,List.flatMap_map,List.map_map,
    Function.comp_def,Equiv.symm_apply_apply]

theorem Index.order_change (a : Index A) (e : A ≃ B) :
    (a.change e).order = a.order.map e := by
  simp only [Index.order,Index.change,List.map_map,Function.comp_def]

abbrev Gen (A : Type) := ∀ {α : Type}, (α → A → Code α) → α → Code α

/-- The local overhead is added per output. Nonemptiness permits
amortizing the outer loop over the inner choices. -/
structure Spec (g : Gen A) (L : List A) (t : ℕ) : Prop where
  pos : 0 < L.length
  val : ∀ {α : Type} (f : α → A → Code α) (s : α),
    (g f s).val = L.foldl (fun z a => (f z a).val) s
  time : ∀ {α : Type} (f : α → A → Code α) (s : α) {C : ℕ},
    (∀ z a, (f z a).time ≤ C) → (g f s).time ≤ L.length * (C+t)

namespace Gen
variable {g : Gen A} {r : Gen B} {L : List A} {R : List B} {t u : ℕ}

def map (g : Gen A) (f : A → B) : Gen B := fun visit s =>
  g (fun z x => .step fun _ => visit z (f x)) s

theorem map_spec (hg : Spec g L t) (f : A → B) : Spec (map g f) (L.map f) (t+1) := by
  constructor
  · simpa using hg.pos
  · intro α v s
    simp only [map,hg.val,Code.val_step,List.foldl_map]
  · intro α v s C hc
    have h := hg.time (fun z x => .step fun _ => v z (f x)) s (C := C+1)
      (fun z x => Nat.succ_le_succ (hc z (f x)))
    rw [List.length_map,show C+(t+1) = C+1+t by omega]
    exact h

def pair (g : Gen A) (r : Gen B) : Gen (A × B) := fun visit s =>
  g (fun z x => .step fun _ => r (fun w y => .step fun _ => visit w (x,y)) z) s

theorem pair_spec (hg : Spec g L t) (hr : Spec r R u) :
    Spec (pair g r) (L.flatMap (fun x => R.map (fun y => (x,y)))) (t+u+2) := by
  have he : (L.flatMap (fun x => R.map (fun y => (x,y)))).length = L.length*R.length := by
    simp [List.length_flatMap]
  constructor
  · rw [he]
    exact Nat.mul_pos hg.pos hr.pos
  · intro α v s
    simp only [pair,hg.val,hr.val,Code.val_step,List.foldl_flatMap,List.foldl_map]
  · intro α v s C hc
    rw [he,mul_assoc]
    have hs (z : α) (x : A) :
        (Code.step fun _ => r (fun w y => .step fun _ => v w (x,y)) z).time ≤
          R.length*(C+1+u)+1 :=
      Nat.succ_le_succ (hr.time _ z (C := C+1) (fun w y => Nat.succ_le_succ (hc w (x,y))))
    refine (hg.time _ s hs).trans (Nat.mul_le_mul_left _ ?_)
    rw [show C+(t+u+2) = (C+1+u) + (1+t) by omega,mul_add R.length (C+1+u),add_assoc]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hr.pos) _

private def down {n : ℕ} (visit : α → Fin n → Code α) :
    (k : ℕ) → k ≤ n → α → Code α
  | 0, _, z => .ret z
  | k+1, h, z => do
    let y ← visit z ⟨k,h⟩
    down visit k (Nat.le_of_succ_le h) y

private theorem down_val {n : ℕ} (visit : α → Fin n → Code α)
    (k : ℕ) (hk : k ≤ n) (z : α) :
    (down visit k hk z).val = (List.ofFn (fun i : Fin k => Fin.castLE hk i)).reverse.foldl
      (fun w x => (visit w x).val) z := by
  induction k generalizing z with
  | zero => simp [down]
  | succ k ih =>
    rw [down,Code.val_bind,ih,List.ofFn_succ' (n := k),List.concat_eq_append,List.reverse_append]
    rfl

private theorem down_time {n C : ℕ} (visit : α → Fin n → Code α) (hc : ∀ z i, (visit z i).time ≤ C)
    (k : ℕ) (hk : k ≤ n) (z : α) : (down visit k hk z).time ≤ k*(C+1) + 1 := by
  induction k generalizing z with
  | zero => simp [down]
  | succ k ih =>
    rw [down,Code.time_bind,Nat.succ_mul]
    have hh := ih (Nat.le_of_succ_le hk) (visit z ⟨k,hk⟩).val
    have hp := hc z ⟨k,hk⟩
    omega

def digit (n : ℕ) : Gen (Fin n) := fun visit z => down visit n le_rfl z

theorem digit_spec (n : ℕ) (hn : 0 < n) : Spec (digit n) (Index.digit n).order 2 := by
  constructor
  · rw [Index.order_length]; exact hn
  · intro α f z
    rw [digit,down_val]
    simp only [Index.order,Index.digit,List.foldl_map]
    rfl
  · intro α f z C hc
    rw [Index.order_length]
    refine (down_time f hc n le_rfl z).trans ?_
    change _ ≤ n*(C+2)
    rw [show C+2 = C+1+1 by omega,mul_add n (C+1),mul_one]
    omega

end Gen

theorem Spec.relax {g : Gen A} {L : List A} {t u : ℕ} (h : Spec g L t) (hu : t ≤ u) :
    Spec g L u :=
  ⟨h.pos,h.val,fun f z _ hc =>
    (h.time f z hc).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hu _))⟩

namespace Gen

def load (p : Code A) (k : {x // x = p.val} → Gen B) : Gen B := fun v s => do
  let x ← attach p
  k x v s

theorem load_spec (p : Code A) (k : {x // x = p.val} → Gen B)
    {L : List B} {t u : ℕ} (hp : p.time ≤ u)
    (h : Spec (k ⟨p.val,rfl⟩) L t) : Spec (load p k) L (t+u+1) := by
  have e : (attach p).val = ⟨p.val,rfl⟩ := Subtype.ext (val_attach p)
  constructor
  · exact h.pos
  · intro α f s
    rw [load,Code.val_bind,e]
    exact h.val f s
  · intro α f s C hc
    rw [load,Code.time_bind,e,time_attach]
    have hv := h.time f s hc
    have hs := Nat.le_mul_of_pos_left (u+1) h.pos
    rw [show C+(t+u+1) = (C+t)+(u+1) by omega,mul_add L.length (C+t)]
    omega

/-- The loop bound is the value of the supplied program. Its target
type carries the mathematical value only as a dependent index. -/
def radix {n : ℕ} (p : Code ℕ) (hp : p.val = n) : Gen (Fin n) :=
  load p fun x => fun visit z => down visit x.val (x.property.trans hp).le z

theorem radix_spec {n : ℕ} (p : Code ℕ) (hp : p.val = n) (hn : 0 < n) {t : ℕ}
    (ht : p.time ≤ t) : Spec (radix p hp) (Index.digit n).order (2+t+1) := by
  subst n
  apply load_spec _ _ ht
  exact digit_spec _ hn

theorem prepared_spec {n : ℕ} (r : ℕ × ℕ) (he : r.1 = n) (p : Code ℕ) (hp : p.val = n)
    (hn : 0 < n) {t : ℕ} (ht : p.time ≤ t) :
    Spec (radix p hp) (Index.prepared r he).order (2+t+1) := by
  subst n
  exact radix_spec _ _ hn ht

section Tables
variable {ι : Type} [LinearOrder ι] {T : ι → Type}

def cells (g : ∀ i, Gen (T i)) :
    (L : List ι) → L.Nodup → Gen (Index.Table T L)
  | [], _ => fun visit z => .step fun _ => visit z (fun _ h => nomatch h)
  | i :: L, h =>
    let hs := List.nodup_cons.mp h
    map (pair (g i) (cells g L hs.2)) (Index.addCell i L hs.1)

theorem cells_spec {g : ∀ i, Gen (T i)} {e : ∀ i, Index (T i)} {t : ℕ}
    (hg : ∀ i, Spec (g i) (e i).order t) (L : List ι) (h : L.Nodup) :
    Spec (cells g L h) (Index.cells e L h).order (L.length * (t+3)+1) := by
  induction L with
  | nil =>
    have hnil : (Index.cells e [] h).order =
        [show Index.Table T [] from fun _ he => nomatch he] := by rfl
    rw [hnil]
    constructor
    · exact Nat.zero_lt_one
    · intro α v s
      rfl
    · intro α v s C hc
      simp only [cells,Code.time_step,List.length_cons,List.length_nil,zero_mul,one_mul,
        zero_add]
      exact Nat.succ_le_succ (hc _ _)
  | cons i L ih =>
    rw [Index.cells,Index.order_change,Index.order_pair]
    apply Spec.relax (map_spec (pair_spec (hg i) (ih (List.nodup_cons.mp h).2)) (Index.addCell i L (List.nodup_cons.mp h).1))
    rw [List.length_cons,Nat.succ_mul]
    omega

variable [Fintype ι]

/-- The program consumes an explicitly constructed row of keys. Equalities
with sorted finite sets only occur in the proofs of the index types. -/
def table (g : ∀ i, Gen (T i)) (keys : Code (List ι))
    (hk : keys.val = (univ : Finset ι).sort (· ≤ ·)) : Gen ((i : ι) → T i) :=
  load keys fun L =>
    have he := L.property.trans hk
    map (cells g L.val (he.symm ▸ sort_nodup _ _))
      (Index.allCells L.val (fun i => by rw [he]; simp))

theorem table_spec {g : ∀ i, Gen (T i)} {e : ∀ i, Index (T i)} {t u : ℕ}
    (hg : ∀ i, Spec (g i) (e i).order t) (keys : Code (List ι))
    (hk : keys.val = (univ : Finset ι).sort (· ≤ ·)) (ht : keys.time ≤ u) :
    Spec (table g keys hk) (Index.table e).order (Fintype.card ι * (t+3)+2+u+1) := by
  apply load_spec _ _ ht
  have aux (L : List ι) (he : L = (univ : Finset ι).sort (· ≤ ·)) :
      Spec (map (cells g L (he.symm ▸ sort_nodup _ _))
        (Index.allCells L (fun i => by rw [he]; simp)))
        (Index.table e).order (Fintype.card ι * (t+3)+2) := by
    subst L
    rw [Index.table,Index.order_change]
    have h := cells_spec hg _ (sort_nodup univ (· ≤ ·))
    have hlen : ((univ : Finset ι).sort (· ≤ ·)).length = Fintype.card ι := by simp
    apply Spec.relax (map_spec h _)
    rw [hlen]
  exact aux _ hk

end Tables
end Gen
end DFVS.RamTicket
