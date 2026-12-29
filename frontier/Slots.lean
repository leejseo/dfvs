import Ports

/-!
# Storage for suspended recursive calls

The active region and each saved region have the same size. A saved region
contains the three masks, a place for the left answer and a contiguous
copy of the parent and both child graphs. The list of vertex keys specifies
the live cells in a bank. No operation clears an entire region.
-/
namespace DFVS.Flat.Slots
open Cslib.WordRAM Induce
variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {p : Indexed.Division V}
  {q w i j s t : ℕ} {M N P : Mem} {xs ys : List ℕ}

def stride (q : ℕ) := 14*q

def width (q : ℕ) := 2*q.log2+8

theorem room (hq : 0 < q) (hf : i ≤ 2*q) :
    Fits (width q) (stride q + i*stride q) := by
  have h : q < 2^(q.log2+1) := (Nat.log2_lt hq.ne').mp (Nat.lt_succ_self _)
  have hh := Nat.mul_self_le_mul_self h.le
  have ht := Nat.mul_le_mul_right (stride q) hf
  rw [Fits,width,show 2*q.log2+8 = (q.log2+1)+(q.log2+1)+6 by omega, pow_add,pow_add]
  unfold stride at *
  rw [show 2*q*(14*q) = 28*(q*q) by ring] at ht
  have hqq : q ≤ q*q := Nat.le_mul_of_pos_left q hq
  omega

theorem capacity (hq : 0 < q) : 2^width q ≤ 256*(q*q) := by
  have h := Nat.log2_self_le hq.ne'
  rw [width,pow_add,Nat.mul_comm 2,pow_mul,sq,Nat.mul_comm]
  exact Nat.mul_le_mul_left 256 (Nat.mul_self_le_mul_self h)

def Keep (M N : Mem) (i j : ℕ) : Prop := ∀ z, i ≤ z → z < j → N z = M z

def WritesIn (M N : Mem) (i j : ℕ) : Prop :=
  ∀ z, z < i ∨ j ≤ z → N z = M z

theorem Keep.refl (M : Mem) (i j : ℕ) : Keep M M i j := fun _ _ _ => rfl

theorem Keep.trans (a : Keep M N i j) (b : Keep N P i j) : Keep M P i j :=
  fun z l h => (b z l h).trans (a z l h)

theorem Keep.sub (a : Keep M N i j) (h : i ≤ s) (e : t ≤ j) : Keep M N s t :=
  fun z l r => a z (h.trans l) (r.trans_le e)

theorem WritesIn.keep (a : WritesIn M N i j) (h : t ≤ i ∨ j ≤ s) : Keep M N s t :=
  fun z l r => a z (by omega)

theorem WritesIn.trans (a : WritesIn M N i j) (b : WritesIn N P i j) : WritesIn M P i j :=
  fun z h => (b z h).trans (a z h)

theorem WritesIn.widen (a : WritesIn M N i j) (h : s ≤ i) (e : j ≤ t) : WritesIn M N s t :=
  fun z l => a z (by omega)

def Words (w : ℕ) (M : Mem) := ∀ z, Fits w (M z)

def BankAt (M : Mem) (key : V → ℕ) (x : Indexed.Mask V) (i : ℕ) :=
  ∀ v, M (key v+i) = (x v).toNat

theorem BankAt.frame {x : Indexed.Mask V} (a : BankAt M key x i) (hk : ∀ v, key v < q)
    (h : Keep M N i (i+q)) : BankAt N key x i :=
  fun v => (h _ (Nat.le_add_left _ _) (by have := hk v; omega)).trans (a v)

def GraphAt (M : Mem) (key : V → ℕ) (d : Indexed.Data V) (i : ℕ) :=
  Block.HoldsList i (pack key d) M

theorem GraphAt.diagonal (g : GraphAt M key d i) :
    Block.HoldsList i (vertices key d) M :=
  (Block.holdsList_append_iff.mp g).1

theorem length_le (key : V → ℕ) (d : Indexed.Data V) :
    (pack key d).length ≤ 2*d.vol := by rw [length_pack,Indexed.Data.vol]; omega

structure Snapshot (q i : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (p : Indexed.Division V) (xs : List ℕ) : Prop where
  a : BankAt M key p.A i
  b : BankAt M key p.B (i+q)
  sep : BankAt M key p.S (i+2*q)
  records : Block.HoldsList (i+8*q) (pack key d ++ xs) M

theorem Snapshot.graph (h : Snapshot q i M key d p xs) :
    GraphAt M key d (i+8*q) :=
  (Block.holdsList_append_iff.mp h.records).1

theorem Snapshot.small (h : Snapshot q i M key d p xs) :
    Snapshot q i M key d p [] :=
  ⟨h.a,h.b,h.sep,by rw [List.append_nil]; exact h.graph⟩

theorem Snapshot.survives (h : Snapshot q i M key d p xs)
    (hk : ∀ v, key v < q) (hl : (pack key d ++ xs).length ≤ 6*q)
    (hm : ∀ z, (i ≤ z ∧ z < i+3*q) ∨ (i+8*q ≤ z ∧ z < i+stride q) → N z = M z) :
    Snapshot q i N key d p xs := by
  refine ⟨h.a.frame hk ?_,h.b.frame hk ?_,h.sep.frame hk ?_,h.records.frame ?_⟩
  all_goals intro z lo hi; exact hm z (by unfold stride; omega)

theorem Snapshot.frame (h : Snapshot q i M key d p xs)
    (hk : ∀ v, key v < q) (hl : (pack key d ++ xs).length ≤ 6*q)
    (hm : Keep M N i (i+stride q)) : Snapshot q i N key d p xs :=
  h.survives hk hl fun z hz => hm z (by omega) (by unfold stride at *; omega)

theorem Snapshot.active (h : Snapshot q 0 M key d p xs) (hk : ∀ v, key v < q) :
    Store.Parent M q key d p := by
  refine ⟨⟨fun v => by have := hk v; omega,h.a⟩,
    ⟨fun v => by have := hk v; omega,?_⟩,
    ⟨fun v => by have := hk v; omega,?_⟩,?_⟩
  · simpa only [Nat.zero_add,BankAt,GraphAt] using h.b
  · simpa only [Nat.zero_add,BankAt,GraphAt] using h.sep
  · simpa only [Nat.zero_add,BankAt,GraphAt] using h.graph

theorem pack_fits (hm : Words w M) (h : Writes M i xs N)
    (hs : ∀ z ∈ xs, Fits w z) : Words w N := by
  intro z
  by_cases hz : z < i ∨ i+xs.length ≤ z
  · rw [h.away z hz]; exact hm z
  have hh : z-i < xs.length := by omega
  have he := h.held.get _ hh
  rw [show i+(z-i) = z by omega] at he
  rw [he]
  exact hs _ (List.getElem_mem _)

theorem small (hk : ∀ v, key v < q) (d : Indexed.Data V) :
    ∀ x ∈ pack key d, x < q := by
  have h (l : List (V × V)) : ∀ x ∈ words key l, x < q := by
    induction l with
    | nil => simp [words]
    | cons a l ih =>
      simp only [words,List.mem_cons]
      rintro _ (rfl|rfl|hx)
      · exact hk _
      · exact hk _
      · exact ih _ hx
  intro x hx
  rcases List.mem_append.mp hx with hl|hr
  · exact h _ _ hl
  · exact h _ _ hr

/-- Indexed routines return mask bits at the live keys. The list search
here specifies the resulting memory without charging for evaluation in Lean. -/
def put (M : Mem) (i q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (x : Indexed.Mask V) (z : ℕ) :=
  if i ≤ z ∧ z < i+q ∧ d.vs.any (fun v => key v == z-i) then
    Store.bits d.vs key x (z-i)
  else M z

theorem put_spec (hm : Words w M) (ho : Fits w 1) (hd : d.Valid) (hn : Keys.Names key q)
    (i : ℕ) (x : Indexed.Mask V) :
    let N := put M i q key d x
    BankAt N key x i ∧ WritesIn M N i (i+q) ∧ Words w N := by
  refine ⟨?_,?_,?_⟩
  · intro v
    have hv := hn.lt v
    have ha : d.vs.any (fun u => key u == key v) = true :=
      List.any_eq_true.mpr ⟨v,hd.verts.all v,by simp⟩
    simp [put,ha,Store.at_key hd hn.inj,show key v+i < i+q by omega]
  · intro z hz
    exact if_neg (by omega)
  intro z
  unfold put
  split
  · apply ho.of_le
    unfold Store.bits
    cases List.any _ _ <;> decide
  exact hm _

end DFVS.Flat.Slots
