import Mixed
import TicketCost
import DFVS.RamTicketWords

/-!
# Representation of the ticket generator by individual RAM digits

A product concatenates two rows of digits. A table is the corresponding
chain of products, in key order. The resulting assignments are injective
and the order is exactly the descending mixed-radix order.
-/
namespace DFVS.Flat.TicketDigits
open RamTicket Finset
open private options_pos from DFVS.RamTicketInner

variable {A B : Type} {w h b : ℕ}

structure Layout (w : ℕ) {A : Type} (c : Index A) where
  maxima : List ℕ
  encode : A → List ℕ
  fits : ∀ x ∈ maxima, Cslib.WordRAM.Fits w x
  size : ∀ a, (encode a).length = maxima.length
  inj : Function.Injective encode
  order : c.order.map encode = Mixed.vectors maxima
  length_le : maxima.length ≤ c.nodes

namespace Layout
variable {c : Index A} {r : Index B}

private theorem ofFn_val (n : ℕ) :
    List.ofFn (fun i : Fin n => i.val) = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.range_succ,← ih]
    rfl

private theorem digit_order (n : ℕ) (hn : 0 < n) :
    (Index.digit n).order.map (fun x => [x.val]) = Mixed.vectors [n-1] := by
  have hh : (Index.digit n).order.map Fin.val = (List.range n).reverse := by
    rw [Index.order,List.map_map,List.map_reverse,List.map_ofFn,← ofFn_val]
    rfl
  rw [show (fun x : Fin n => [x.val]) = (fun x => [x]) ∘ Fin.val from rfl,
    ← List.map_map,hh,Mixed.vectors,Mixed.rows,Nat.sub_add_cancel hn]
  generalize (List.range n).reverse = L
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons,List.flatMap_cons,ih]
    rfl

def digit (n : ℕ) (hn : 0 < n) (hf : Cslib.WordRAM.Fits w n) :
    Layout w (Index.digit n) where
  maxima := [n-1]
  encode x := [x.val]
  fits x hx := by
    obtain rfl := List.mem_singleton.mp hx
    exact hf.of_le (Nat.sub_le _ _)
  size _ := rfl
  inj := by
    intro x y h
    exact Fin.ext (List.cons.inj h).1
  order := digit_order n hn
  length_le := le_rfl

def prepared {n : ℕ} (r : ℕ × ℕ) (he : r.1 = n) (hn : 0 < n)
    (hf : Cslib.WordRAM.Fits w n) : Layout w (Index.prepared r he) where
  maxima := [n-1]
  encode x := [x.val]
  fits := (digit n hn hf).fits
  size _ := rfl
  inj := (digit n hn hf).inj
  order := by subst n; exact digit_order _ hn
  length_le := le_rfl

def change (u : Layout w c) (e : A ≃ B) : Layout w (c.change e) where
  maxima := u.maxima
  encode x := u.encode (e.symm x)
  fits := u.fits
  size x := u.size _
  inj := u.inj.comp e.symm.injective
  order := by
    rw [Index.order_change,List.map_map]
    simp only [Function.comp_def,Equiv.symm_apply_apply,u.order]
  length_le := u.length_le.trans (Nat.le_succ _)

def pair (u : Layout w c) (v : Layout w r) : Layout w (c.pair r) where
  maxima := u.maxima ++ v.maxima
  encode x := u.encode x.1 ++ v.encode x.2
  fits x hx := (List.mem_append.mp hx).elim (u.fits x) (v.fits x)
  size x := by rw [List.length_append,u.size,v.size,List.length_append]
  inj := by
    intro x y h
    obtain ⟨a,b⟩ := List.append_inj h ((u.size x.1).trans (u.size y.1).symm)
    exact Prod.ext (u.inj a) (v.inj b)
  order := by
    rw [Index.order_pair,Mixed.vectors_append,← u.order,← v.order]
    simp only [List.map_flatMap,List.map_map,List.flatMap_map,Function.comp_def]
  length_le := by
    rw [List.length_append]
    exact (Nat.add_le_add u.length_le v.length_le).trans (Nat.le_succ _)

section Tables
variable {ι : Type} [LinearOrder ι] {T : ι → Type} {a : ∀ i, Index (T i)}

def empty (T : ι → Type) : Layout w (Index.nilTable T) where
  maxima := []
  encode _ := []
  fits x h := by simp at h
  size _ := rfl
  inj := by
    intro x y _
    funext i hi
    contradiction
  order := rfl
  length_le := Nat.zero_le _

def cells (u : ∀ i, Layout w (a i)) :
    (L : List ι) → (h : L.Nodup) → Layout w (Index.cells a L h)
  | [], _ => empty T
  | i :: L, h =>
    let h' := List.nodup_cons.mp h
    ((u i).pair (cells u L h'.2)).change (Index.addCell i L h'.1)

def table [Fintype ι] (u : ∀ i, Layout w (a i)) : Layout w (Index.table a) :=
  let L := (univ : Finset ι).sort (· ≤ ·)
  (cells u L (sort_nodup _ _)).change (Index.allCells L (fun i => by simp [L]))

end Tables

theorem length_vectors (u : Layout w c) : (Mixed.vectors u.maxima).length = c.limit := by
  rw [← u.order,List.length_map,Index.order_length]

theorem time (u : Layout w c) : Mixed.cost u.maxima ≤ (14*c.nodes+5)*c.limit := by
  refine (Mixed.cost_le u.maxima).trans ?_
  rw [u.length_vectors]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ u.length_le) _)

end Layout
def outerDigits (h b : ℕ) : Layout (wordBits h b) (outer h b) := by
  have hf := (counter_fits h b).2.1
  rw [power_eq] at hf
  exact (Layout.digit _ (Nat.pow_pos (by decide))
    (hf.down (Nat.pow_le_pow_right (by decide) (Nat.le_add_right h b)))).pair
    (Layout.digit _ (Nat.pow_pos (by decide)) hf)

theorem outer_maxima (h b : ℕ) : (outerDigits h b).maxima = [2^h-1,2^(h+b)-1] := rfl

theorem outer_encode (x : Outer h b) :
    (outerDigits h b).encode x = [x.1.val,x.2.val] := rfl

variable (p : Profile h b)

def maskDigits : Layout (wordBits h b) (masks p) := by
  apply Layout.table
  intro i
  exact Layout.prepared _ _ (Nat.choose_pos (anchor_antitone _ _ _ (Nat.le_succ _)))
    (mask_fits p _)

def cutDigits : Layout (wordBits h b) (cuts p) :=
  Layout.table (fun j => Layout.digit _ (Nat.pow_pos (by decide)) (cut_fits p j))

def splitDigits (i : ℕ) (hi : i < levels p.H) (a : ↥(starts p.H p.r (i+1))) :
    Layout (wordBits h b) (RamTicket.split p i a) := by
  apply Layout.pair
  · unfold options
    exact Layout.prepared _ _ (options_pos p i a) (option_fits p i a).2.2
  · apply Layout.table
    exact fun _ => Layout.digit _ (period_pos _) (tower_fits p hi).2

def planDigits : Layout (wordBits h b) (plan p) := by
  apply Layout.table
  intro i
  exact Layout.table (splitDigits p i (mem_range.mp i.property))

def layout : Layout (wordBits h b) (ticket p) :=
  (maskDigits p).pair ((cutDigits p).pair (planDigits p))

theorem cells_le : (layout p).maxima.length ≤ 16*(h+1)^3 :=
  (layout p).length_le.trans (ticket_nodes p)

theorem time_le :
    Mixed.cost (layout p).maxima ≤ (224*(h+1)^3+5)*(ticket p).order.length := by
  refine (layout p).time.trans ?_
  rw [Index.order_length]
  have := ticket_nodes p
  exact Nat.mul_le_mul_right _ (by omega)

end DFVS.Flat.TicketDigits
