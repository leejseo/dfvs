import DFVS.RamWord

/-!
# Short-word addition for the indexed solver

A scalar is supplied as a vector of limbs, least significant first. A
transition reads a limb from each operand, adds with a one-bit carry and
writes one limb of the destination. Scratch contents can be arbitrary.
The halt predicate is the end of the vector. No final all-limbs test is
needed. All operations on digit values in the transition use BitVec.

The encoding and the natural-number prefix sums specify the interface.
They do not occur in the transition. The cursor addresses this one array.
The bounds here concern scalar arithmetic and do not simulate the address
space or the typed frames of the full indexed program.
-/

namespace DFVS.Indexed.Limb
open Function Finset
variable {q n : ℕ}

abbrev Digits (q n : ℕ) := Vector (BitVec q) n

/-- The two intermediate additions both have one extra bit. -/
def wide (a b : BitVec q) (c : BitVec 1) : BitVec (q+1) :=
  a.setWidth (q+1) + b.setWidth (q+1) + c.setWidth (q+1)

def low (x : BitVec (q+1)) : BitVec q := x.setWidth q
def high (x : BitVec (q+1)) : BitVec 1 := (x >>> q).setWidth 1

theorem wide_exact (a b : BitVec q) (c : BitVec 1) :
    (wide a b c).toNat = a.toNat + b.toNat + c.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have h₁ : (a.setWidth (q+1)).toNat + (b.setWidth (q+1)).toNat < 2^(q+1) := by
    rw [BitVec.toNat_setWidth_of_le (by omega),BitVec.toNat_setWidth_of_le (by omega),pow_succ]
    omega
  have h₂ : (a.setWidth (q+1) + b.setWidth (q+1)).toNat + (c.setWidth (q+1)).toNat <
      2^(q+1) := by
    rw [BitVec.toNat_add_of_lt h₁,BitVec.toNat_setWidth_of_le (by omega),
      BitVec.toNat_setWidth_of_le (by omega),BitVec.toNat_setWidth_of_le (by omega),pow_succ]
    omega
  rw [wide,BitVec.toNat_add_of_lt h₂,BitVec.toNat_add_of_lt h₁,
    BitVec.toNat_setWidth_of_le (by omega),BitVec.toNat_setWidth_of_le (by omega),
    BitVec.toNat_setWidth_of_le (by omega)]

theorem split (x : BitVec (q+1)) :
    (low x).toNat + 2^q * (high x).toNat = x.toNat := by
  have h : x.toNat / 2^q < 2^1 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add,add_comm 1 q]
    exact x.isLt
  rw [low,high,BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt h,Nat.mod_add_div]

structure State (q n : ℕ) where
  cursor : Fin (n+1)
  out : Digits q n
  carry : BitVec 1

def start (scratch : Digits q n) : State q n := ⟨0,scratch,0⟩
def done (z : State q n) := z.cursor.val = n

/-- Bounds for the two reads, one write and the increment are carried by
the guard. The destination is never read by the adder. -/
def step (x y : Digits q n) (z : State q n) : State q n :=
  if h : z.cursor.val < n then
    let t := wide x[z.cursor.val] y[z.cursor.val] z.carry
    ⟨⟨z.cursor.val+1,Nat.succ_lt_succ h⟩,z.out.set z.cursor.val (low t) h,high t⟩
  else z

def run (x y scratch : Digits q n) : State q n := (step x y)^[n] (start scratch)

theorem step_done (x y : Digits q n) (z : State q n) (h : done z) : step x y z = z :=
  dif_neg (by unfold done at h; omega)

/-- The low i limbs, interpreted in base 2^q. -/
def partialValue (a : Digits q n) (i : ℕ) :=
  ∑ j ∈ range i, (2^q)^j * (if h : j < n then a[j].toNat else 0)

def value (a : Digits q n) := partialValue a n

@[simp] theorem partialValue_zero (a : Digits q n) : partialValue a 0 = 0 := by simp [partialValue]

theorem partialValue_succ (a : Digits q n) (i : ℕ) (hi : i < n) :
    partialValue a (i+1) = partialValue a i + (2^q)^i * a[i].toNat := by
  rw [partialValue,sum_range_succ,dif_pos hi]
  rfl

theorem partialValue_set (a : Digits q n) (i : ℕ) (hi : i < n) (b : BitVec q) :
    partialValue (a.set i b hi) i = partialValue a i := by
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have h : j < n := hj'.trans hi
  rw [dif_pos h,dif_pos h,Vector.getElem_set_ne hi h hj'.ne']

theorem partialValue_lt (a : Digits q n) (i : ℕ) (hi : i ≤ n) : partialValue a i < (2^q)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [partialValue_succ a i hi,pow_succ]
    have h := Nat.mul_le_mul_left ((2^q)^i) a[i].isLt
    rw [Nat.mul_succ] at h
    have := ih (by omega)
    omega

private theorem advance (x y : Digits q n) (z : State q n) {i : ℕ} (hi : i < n)
    (hz : z.cursor.val = i)
    (he : partialValue z.out i + (2^q)^i * z.carry.toNat = partialValue x i + partialValue y i) :
    (step x y z).cursor.val = i+1 ∧
      partialValue (step x y z).out (i+1) + (2^q)^(i+1) * (step x y z).carry.toNat =
        partialValue x (i+1) + partialValue y (i+1) := by
  subst i
  rw [step,dif_pos hi]
  refine ⟨rfl,?_⟩
  dsimp only
  rw [partialValue_succ _ _ hi,partialValue_set,Vector.getElem_set_self,partialValue_succ x _ hi,
    partialValue_succ y _ hi,pow_succ,add_assoc,mul_assoc,← mul_add,split,wide_exact]
  rw [mul_add,mul_add]
  omega

theorem invariant (x y scratch : Digits q n) (i : ℕ) (hi : i ≤ n) :
    let z := (step x y)^[i] (start scratch)
    z.cursor.val = i ∧ partialValue z.out i + (2^q)^i * z.carry.toNat = partialValue x i + partialValue y i := by
  induction i with
  | zero => simp [start]
  | succ i ih =>
    rw [iterate_succ_apply']
    exact advance x y _ hi (ih (by omega)).1 (ih (by omega)).2

/-- Exactly n active transitions. This includes the case of an empty vector. -/
theorem first (x y scratch : Digits q n) :
    done (run x y scratch) ∧ ∀ i < n, ¬done ((step x y)^[i] (start scratch)) := by
  refine ⟨(invariant x y scratch n le_rfl).1,?_⟩
  intro i hi
  unfold done
  rw [(invariant x y scratch i hi.le).1]
  exact hi.ne

theorem run_spec (x y scratch : Digits q n) :
    let z := run x y scratch
    value z.out + (2^q)^n * z.carry.toNat = value x + value y :=
  (invariant x y scratch n le_rfl).2

theorem run_mod (x y scratch : Digits q n) :
    value (run x y scratch).out = (value x + value y) % (2^q)^n := by
  rw [← run_spec x y scratch,Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt (partialValue_lt _ _ le_rfl)).symm

theorem run_exact (x y scratch : Digits q n) (h : value x + value y < (2^q)^n) :
    value (run x y scratch).out = value x + value y ∧ (run x y scratch).carry = 0 := by
  have he := run_spec x y scratch
  dsimp only at he
  have hv := (run_mod x y scratch).trans (Nat.mod_eq_of_lt h)
  refine ⟨hv,BitVec.eq_of_toNat_eq ?_⟩
  have hz : (2^q)^n * (run x y scratch).carry.toNat = 0 := by omega
  change (run x y scratch).carry.toNat = 0
  exact (Nat.mul_eq_zero.mp hz).resolve_left (Nat.pow_pos (Nat.two_pow_pos _)).ne'

/-- Mathematical representation map. The input words to the addition
machine are the entries of the vector, already stored in memory. -/
def encode (q n u : ℕ) : Digits q n :=
  Vector.ofFn fun i => BitVec.ofNat q (u / (2^q)^i.val)

theorem partialValue_encode (u i : ℕ) (hi : i ≤ n) :
    partialValue (encode q n u) i + (2^q)^i * (u / (2^q)^i) = u := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [partialValue_succ _ _ hi,encode,Vector.getElem_ofFn,BitVec.toNat_ofNat,pow_succ,
      ← Nat.div_div_eq_div_mul,add_assoc,mul_assoc,← mul_add,Nat.mod_add_div]
    exact ih (by omega)

theorem value_encode (u : ℕ) (h : u < (2^q)^n) : value (encode q n u) = u := by
  have e := partialValue_encode (q := q) u n le_rfl
  rw [Nat.div_eq_of_lt h,mul_zero,add_zero] at e
  exact e

/-! ## Capacity and the parameter dependence of the running time -/

def count (s : Size) := 285*(s.k+1)^2
def width (s : Size) := s.volume.log2+1
abbrev Scalar (s : Size) := Digits (width s) (count s)

variable (s : Size)

theorem scalar_capacity : s.bits ≤ count s * width s := by
  have hlog := Nat.mul_le_mul_left s.k (logStar_le_self s.k)
  refine s.bitwidth.trans ?_
  have h : 1 ≤ (s.k+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hv := Nat.mul_le_mul_right s.volume.log2 h
  unfold count width
  nlinarith

theorem capacity : 2^s.bits ≤ (2^width s)^count s := by
  rw [← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) (scalar_capacity s)

/-- When the budget is at most the vertex count, the cursor and every
array address fit in two short words and nine extra bits. -/
theorem cursor_bound (hk : s.k ≤ s.n) : count s < 2^(9+2*width s) := by
  have h : s.k+1 < 2^width s := lt_of_le_of_lt (by unfold Size.volume; omega) s.volume_fit
  rw [pow_add,mul_comm 2 (width s),pow_mul]
  exact Nat.mul_lt_mul_of_lt_of_le (by decide : 285 < 2^9) (Nat.pow_le_pow_left h.le 2)
    (by positivity)

theorem short_word_overhead (d : ℕ) :
    s.limit * (count s)^d ≤ 2^(s.k*logStar s.k + (264+9*d)*(s.k+1))*s.volume := by
  have h : count s ≤ 2^(9+2*s.k) := by
    rw [pow_add, Nat.mul_comm 2 s.k, pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self _)
  rw [s.limit_eq, mul_right_comm]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h d))) ?_
  rw [← pow_mul, ← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  unfold Size.exponent
  nlinarith

/-- A fixed positive coefficient can be absorbed in the same way as
the polynomial degree. This is a cost calculation for a specified
overhead and does not assume the entire solver has been compiled. -/
theorem polynomial_overhead (C d : ℕ) {u : ℕ} (hu : u ≤ C * (count s)^d) :
    s.limit * u ≤ 2^(s.k*logStar s.k + (264+9*d+C)*(s.k+1))*s.volume := by
  have hc : C ≤ 2^(C*(s.k+1)) :=
    (Nat.lt_two_pow_self.le : C ≤ 2^C).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ (by omega)))
  refine (Nat.mul_le_mul_left _ hu).trans ?_
  rw [mul_left_comm s.limit,add_mul (264+9*d),← add_assoc,pow_add,mul_right_comm]
  simpa only [mul_comm] using Nat.mul_le_mul hc (short_word_overhead s d)

def ofWord (x : Control.Word s.bits) : Scalar s := encode (width s) (count s) x.val

@[simp] theorem value_ofWord (x : Control.Word s.bits) : value (ofWord s x) = x.val :=
  value_encode _ (x.isLt.trans_le (capacity s))

theorem sum_words (x y : Control.Word s.bits) (scratch : Scalar s)
    (h : x.val+y.val < 2^s.bits) :
    let z := run (ofWord s x) (ofWord s y) scratch
    value z.out = x.val+y.val ∧ z.carry = 0 := by
  simpa only [value_ofWord] using run_exact (ofWord s x) (ofWord s y) scratch
    (by rw [value_ofWord,value_ofWord]; exact h.trans_le (capacity s))

/-- The serial number in the indexed driver advances once per transition.
The two operand banks may have any representation with the indicated
values. A single vector representing one may be reused at every step. -/
theorem step_serial {α : Type} (highWord : Control.Last s.bits)
    (z : WordRAM.State s.bits α) (hz : z.1.val < s.limit)
    (x one scratch : Scalar s) (hx : value x = z.1.val) (ho : value one = 1) :
    let a := run x one scratch
    value a.out = (WordRAM.stepAt highWord z).1.val ∧ a.carry = 0 := by
  have hf := s.clock_fit
  have he := highWord.property
  have hp : z.1.val < highWord.val.val := by omega
  have hr := run_exact x one scratch (by
    rw [hx,ho]
    exact lt_of_le_of_lt (Nat.succ_le_of_lt hz) (hf.trans_le (capacity s)))
  simp only [WordRAM.stepAt,dif_pos hp,hx,ho] at hr ⊢
  exact hr


/-! ## Serial numbers without repeated encoding

The two writable banks exchange roles at the end of a pass. The
constant bank holds one. Each call of serialStep still visits just
one pair of input limbs and writes one output limb.
-/

def serialStep (one : Digits q n) (z : Digits q n × State q n) :
    Digits q n × State q n :=
  let a := step z.1 one z.2
  if a.cursor.val = n then (a.out,start z.1) else (z.1,a)

private theorem serial_partial (x one scratch : Digits q n) (i : ℕ) (hi : i < n) :
    (serialStep one)^[i] (x,start scratch) = (x,(step x one)^[i] (start scratch)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply',ih (by omega),serialStep]
    dsimp only
    have he := (first x one scratch).2 _ hi
    unfold done at he
    rw [← iterate_succ_apply' (step x one) i (start scratch),if_neg he]

theorem serial_pass (x one scratch : Digits q n) (hn : 0 < n) :
    (serialStep one)^[n] (x,start scratch) = ((run x one scratch).out,start x) := by
  cases n with
  | zero => omega
  | succ i =>
    rw [iterate_succ_apply',serial_partial x one scratch i (by omega),serialStep]
    dsimp only
    have he := (first x one scratch).1
    unfold done run at he
    rw [← iterate_succ_apply' (step x one) i (start scratch),if_pos he]
    rfl

theorem serial_value (x one scratch : Scalar s) (hx : value x = 0) (ho : value one = 1)
    (t : ℕ) (ht : t ≤ s.limit) :
    let z := (serialStep one)^[t * count s] (x,start scratch)
    value z.1 = t ∧ ∃ b, z.2 = start b := by
  induction t with
  | zero => exact ⟨by simpa using hx,scratch,by simp⟩
  | succ t ih =>
    obtain ⟨he,b,hb⟩ := ih (by omega)
    let z := (serialStep one)^[t * count s] (x,start scratch)
    have hpair : z = (z.1,start b) := Prod.ext rfl hb
    have hval : value z.1 = t := he
    have hu : value z.1 + value one < (2^width s)^count s := by
      rw [hval,ho]
      exact ht.trans_lt (s.clock_fit.trans_le (capacity s))
    have hc : 0 < count s := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))
    have hpass := serial_pass z.1 one b hc
    rw [Nat.succ_mul,add_comm,iterate_add_apply]
    change value ((serialStep one)^[count s] z).1 = t+1 ∧
      ∃ b, ((serialStep one)^[count s] z).2 = start b
    rw [hpair,hpass]
    exact ⟨(run_exact _ _ b hu).1.trans (by rw [hval,ho]),z.1,rfl⟩

/-- Starting with zero and one in separate banks, t groups of count s
limb transitions reproduce the serial field of the first t indexed
transitions. The estimate accounts for every carry pass, including
those whose carry vanishes before the most significant digit. -/
theorem serial_run {α : Type} (highWord : Control.Last s.bits) (p : Code α)
    (m : Control.Bank s.bits)
    (x one scratch : Scalar s) (hx : value x = 0) (ho : value one = 1)
    (t : ℕ) (ht : t ≤ s.limit) :
    value ((serialStep one)^[t * count s] (x,start scratch)).1 =
      ((WordRAM.stepAt highWord)^[t] (WordRAM.boot p m)).1.val ∧
    t * count s ≤ 2^(s.k*logStar s.k + 273*(s.k+1))*s.volume := by
  constructor
  · rw [WordRAM.stepAt_eq,WordRAM.run p m (ht.trans_lt s.clock_fit)]
    exact (serial_value s x one scratch hx ho t ht).1
  · apply (Nat.mul_le_mul_right (count s) ht).trans
    simpa using short_word_overhead s 1

/-! ## Initializing the two operand banks

The initialization pass writes both arrays in parallel at the same
index. The third array is scratch for the first addition and can be
left untouched.
-/

structure Init (q n : ℕ) where
  cursor : Fin (n+1)
  zeros : Digits q n
  ones : Digits q n

def initStep (z : Init q n) : Init q n :=
  if h : z.cursor.val < n then
    ⟨⟨z.cursor.val+1,Nat.succ_lt_succ h⟩,
      z.zeros.set z.cursor.val 0 h,
      z.ones.set z.cursor.val (if z.cursor.val = 0 then 1 else 0) h⟩
  else z

def seed (x y : Digits q n) : Init q n := ⟨0,x,y⟩

private theorem seed_invariant (x y : Digits q n) (hq : 0 < q) (i : ℕ) (hi : i ≤ n) :
    let z := initStep^[i] (seed x y)
    z.cursor.val = i ∧ partialValue z.zeros i = 0 ∧
      partialValue z.ones i = if i = 0 then 0 else 1 := by
  induction i with
  | zero => simp [seed]
  | succ i ih =>
    obtain ⟨hc,hz,ho⟩ := ih (by omega)
    rw [iterate_succ_apply']
    let z := initStep^[i] (seed x y)
    have ha : z.cursor.val < n := by rw [show z.cursor.val = i from hc]; exact hi
    dsimp only
    rw [initStep,dif_pos ha]
    dsimp only
    simp only [hc,partialValue_succ _ _ (show i < n from hi),partialValue_set,
      Vector.getElem_set_self,hz,ho]
    by_cases h : i = 0
    · subst i
      simp [BitVec.toNat_one hq]
    · simp [h]

theorem seed_spec (x y : Digits q n) (hq : 0 < q) (hn : 0 < n) :
    let a := initStep^[n] (seed x y)
    a.cursor.val = n ∧ value a.zeros = 0 ∧ value a.ones = 1 ∧
      ∀ i < n, (initStep^[i] (seed x y)).cursor.val < n := by
  obtain ⟨hc,hz,ho⟩ := seed_invariant x y hq n le_rfl
  rw [if_neg hn.ne'] at ho
  exact ⟨hc,hz,ho,fun i hi => (seed_invariant x y hq i hi.le).1.trans_lt hi⟩

/-- With three arbitrary initial vectors, the counter takes one pass to
initialize and exactly one more pass per simulated increment. -/
theorem serial_from_scratch {α : Type} (highWord : Control.Last s.bits) (p : Code α)
    (m : Control.Bank s.bits) (x y scratch : Scalar s) (t : ℕ) (ht : t ≤ s.limit) :
    let a := initStep^[count s] (seed x y)
    value ((serialStep a.ones)^[t * count s] (a.zeros,start scratch)).1 =
      ((WordRAM.stepAt highWord)^[t] (WordRAM.boot p m)).1.val ∧
    count s + t * count s ≤ 2^(s.k*logStar s.k + 274*(s.k+1))*s.volume := by
  have hc : 0 < count s := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))
  obtain ⟨_,hz,ho,_⟩ := seed_spec x y (Nat.succ_pos _) hc
  refine ⟨(serial_run s highWord p m _ _ scratch hz ho t ht).1,?_⟩
  have hs : 0 < s.limit := by
    rw [s.limit_eq]
    exact Nat.mul_pos (Nat.two_pow_pos _) s.volume_pos
  have h := Nat.mul_le_mul_right 2 (short_word_overhead s 1)
  rw [pow_one,mul_right_comm _ s.volume 2,← pow_succ] at h
  refine le_trans ?_ (h.trans ?_)
  · have h₀ := Nat.le_mul_of_pos_left (count s) hs
    have h₁ := Nat.mul_le_mul_right (count s) ht
    omega
  · apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    omega

end DFVS.Indexed.Limb
