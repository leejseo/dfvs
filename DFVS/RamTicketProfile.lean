import DFVS.Choices
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Unary codes for the outer profiles

Read a counter bit by bit from the least significant end. A one closes
a block and the number of zeros before it is the associated digit.
Trailing zeros encode nothing. Widths store w-1, and separator sizes
store z, so h and h+b bits respectively suffice.
-/
namespace DFVS.RamTicket
open Finset

def bump : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x+1) :: xs

/-- Return the digits and the number of calls, including the final
empty suffix. No list of bit strings is stored. -/
def unpack : ℕ → ℕ → List ℕ × ℕ
  | 0, _ => ([],1)
  | k+1, a =>
    let y := unpack k (a/2)
    (if a%2 = 0 then bump y.1 else 0 :: y.1, y.2+1)

theorem unpack_cost (k a : ℕ) : (unpack k a).2 = k+1 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih _)

theorem unpack_length (k a : ℕ) : (unpack k a).1.length ≤ k := by
  induction k generalizing a with
  | zero => exact le_rfl
  | succ k ih =>
    have h := ih (a/2)
    have e (L : List ℕ) : (bump L).length = L.length := by cases L <;> rfl
    simp only [unpack]
    split <;> simp only [e,List.length_cons] <;> omega

def digits : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 1 + digits xs

def pack : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x * (1 + 2*pack xs)

theorem pack_bound (xs : List ℕ) : pack xs < 2^digits xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [pack,digits,add_assoc,pow_add,pow_add,pow_one]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

private theorem pack_bump (xs : List ℕ) : pack (bump xs) = 2*pack xs := by
  cases xs with
  | nil => rfl
  | cons x xs => rw [bump,pack,pack,pow_succ',mul_assoc]

theorem pack_unpack (k a : ℕ) (ha : a < 2^k) : pack (unpack k a).1 = a := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at ha
    exact (Nat.eq_zero_of_le_zero (by omega : a ≤ 0)).symm
  | succ k ih =>
    rw [pow_succ'] at ha
    have h := ih (a/2) (by omega)
    simp only [unpack]
    split
    · rw [pack_bump,h]
      omega
    · rw [pack,h,pow_zero,one_mul]
      omega

theorem unpack_pack (xs : List ℕ) (k : ℕ) (h : digits xs ≤ k) :
    (unpack k (pack xs)).1 = xs := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs => simp [digits] at h
  | succ k ih =>
    cases xs with
    | nil =>
      have hn := ih [] (Nat.zero_le _)
      simp only [unpack,pack,Nat.zero_div,Nat.zero_mod,if_true] at hn ⊢
      rw [hn,bump]
    | cons x xs =>
      rw [digits] at h
      cases x with
      | zero =>
        simp only [unpack,pack,pow_zero,one_mul]
        rw [if_neg (by omega),show (1+2*pack xs)/2 = pack xs by omega,ih xs (by omega)]
      | succ x =>
        have he : pack ((x+1)::xs) = 2*pack (x::xs) := pack_bump (x::xs)
        simp only [he,unpack]
        rw [if_pos (by omega),show 2*pack (x::xs)/2 = pack (x::xs) by omega,
          ih (x::xs) (by rw [digits]; omega),bump]

private def sample (d H : ℕ) (f : ℕ → ℕ) :=
  List.ofFn fun j : Fin H => f (j.val+1) - d

def read (d : ℕ) (xs : List ℕ) (j : ℕ) :=
  if h : 1 ≤ j ∧ j ≤ xs.length then xs[j-1]'(by omega) + d else 0

private theorem sample_length (d H : ℕ) (f : ℕ → ℕ) : (sample d H f).length = H :=
  List.length_ofFn

private theorem read_sample (d H : ℕ) (f : ℕ → ℕ)
    (hp : ∀ j ∈ Icc 1 H, d ≤ f j) (hz : ∀ j, j ∉ Icc 1 H → f j = 0) :
    read d (sample d H f) = f := by
  funext j
  rw [read]
  split
  next h =>
    rw [sample_length] at h
    simp only [sample,List.getElem_ofFn,Nat.sub_add_cancel h.1,Nat.sub_add_cancel (hp j (mem_Icc.mpr h))]
  next h =>
    rw [sample_length] at h
    exact (hz j (mt mem_Icc.mp h)).symm

private theorem sample_read (d : ℕ) (xs : List ℕ) :
    sample d xs.length (read d xs) = xs := by
  apply List.ext_getElem (sample_length _ _ _)
  intro i _ hi
  simp only [sample,List.getElem_ofFn,read,dif_pos (show 1 ≤ i+1 ∧ i+1 ≤ xs.length by omega),
    Nat.add_sub_cancel]

private theorem digits_append (xs ys : List ℕ) : digits (xs ++ ys) = digits xs + digits ys := by
  induction xs with
  | nil => simp [digits]
  | cons x xs ih => simp only [List.cons_append,digits,ih,add_assoc]

private theorem sample_digits (d H : ℕ) (f : ℕ → ℕ) :
    digits (sample d H f) = ∑ j ∈ Icc 1 H, (f j - d + 1) := by
  induction H with
  | zero => simp [sample,digits]
  | succ H ih =>
    unfold sample at ih ⊢
    rw [List.ofFn_succ',List.concat_eq_append,digits_append,upto_succ]
    simp only [Fin.val_castSucc,ih,digits,Fin.val_last,Nat.add_zero]

/-- Check the two parsed vectors before constructing a dependent profile.
The positive widths and zero extension are automatic. -/
def parse (h b : ℕ) (xs ys : List ℕ) : Option (Profile h b) :=
  let H := xs.length
  let w := read 1 xs
  let z := read 0 ys
  if hc : H ≤ h ∧ ys.length = H ∧
      (∑ j ∈ Icc 1 H, w j) = h ∧ (∑ j ∈ Icc 1 H, z j) ≤ b then
    some {
      H := H
      w := w
      z := z
      ht := hc.1
      pos := by
        intro j hj
        have hm : 1 ≤ j ∧ j ≤ xs.length := mem_Icc.mp hj
        simp only [w,read,dif_pos hm]
        exact Nat.succ_pos _
      sw := hc.2.2.1
      sz := hc.2.2.2
      pad := by
        intro j hj
        have hx : ¬ (1 ≤ j ∧ j ≤ H) := mt mem_Icc.mpr hj
        have hy : ¬ (1 ≤ j ∧ j ≤ ys.length) := by rwa [hc.2.1]
        exact ⟨dif_neg hx,dif_neg hy⟩ }
  else none

variable {h b : ℕ}
private def widths (p : Profile h b) := sample 1 p.H p.w
private def sizes (p : Profile h b) := sample 0 p.H p.z

private theorem widths_bits (p : Profile h b) : digits (widths p) = h := by
  rw [widths,sample_digits]
  exact (sum_congr rfl fun j hj => Nat.sub_add_cancel (p.pos j hj)).trans p.sw

private theorem sizes_bits (p : Profile h b) : digits (sizes p) ≤ h+b := by
  rw [sizes,sample_digits]
  simp only [Nat.sub_zero,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one,
    Nat.card_Icc,Nat.add_sub_cancel]
  exact (Nat.add_le_add p.sz p.ht).trans_eq (add_comm b h)

private theorem parse_profile (p : Profile h b) :
    parse h b (widths p) (sizes p) = some p := by
  have hw : read 1 (widths p) = p.w :=
    read_sample _ _ _ p.pos (fun j hj => (p.pad j hj).1)
  have hz : read 0 (sizes p) = p.z :=
    read_sample _ _ _ (fun _ _ => Nat.zero_le _) (fun j hj => (p.pad j hj).2)
  have hx : (widths p).length = p.H := sample_length _ _ _
  have hy : (sizes p).length = p.H := sample_length _ _ _
  simp only [parse,hx,hy,hw,hz,p.ht,p.sw,p.sz,and_self,dif_pos]

private theorem parse_vectors {xs ys : List ℕ} {p : Profile h b}
    (hp : parse h b xs ys = some p) : widths p = xs ∧ sizes p = ys := by
  simp only [parse] at hp
  split at hp
  next hc =>
    obtain rfl := Option.some.inj hp
    exact ⟨sample_read _ _,by simp only [sizes,← hc.2.1,sample_read]⟩
  · contradiction

/-- The two independently bounded binary counters. -/
abbrev Outer (h b : ℕ) := Fin (2^h) × Fin (2^(h+b))

def parseOuter {h b : ℕ} (a : Outer h b) : Option (Profile h b) × ℕ :=
  let w := unpack h a.1
  let z := unpack (h+b) a.2
  (parse h b w.1 z.1, w.2 + z.2 + 1)

theorem parse_cost (a : Outer h b) : (parseOuter a).2 = 2*h+b+3 := by
  simp only [parseOuter,unpack_cost]
  omega

def encode (p : Profile h b) : Outer h b :=
  (⟨pack (widths p), (pack_bound _).trans_le (by rw [widths_bits])⟩,
   ⟨pack (sizes p), (pack_bound _).trans_le (Nat.pow_le_pow_right (by decide) (sizes_bits p))⟩)

theorem parse_encode (p : Profile h b) : (parseOuter (encode p)).1 = some p := by
  simp only [parseOuter,encode,unpack_pack _ _ (widths_bits p).le,
    unpack_pack _ _ (sizes_bits p),parse_profile]

theorem encode_parse {a : Outer h b} {p : Profile h b}
    (he : (parseOuter a).1 = some p) : encode p = a := by
  obtain ⟨hw,hz⟩ := parse_vectors he
  exact Prod.ext (Fin.ext ((congrArg pack hw).trans (pack_unpack _ _ a.1.isLt)))
    (Fin.ext ((congrArg pack hz).trans (pack_unpack _ _ a.2.isLt)))

end DFVS.RamTicket
