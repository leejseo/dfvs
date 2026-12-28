import DFVS.RamNetBase

/-!
# Physical offsets for indexed graph tables

Each vertex keeps its original name throughout the recursion. Two names
form an ordered pair in radix n+1. A tag separates the different kinds of
keys. All data used in computing an offset are tags, direction bits and
original names. Neither the set of arcs nor a list of active vertices is
consulted.

The offsets are local to a bank. Separate banks can use the same encoding,
and the lookup and write laws below hold for arbitrary initial contents.
-/

namespace DFVS.RamAddress
open Function Cut.Net RamFlow Indexed

variable {n : ℕ} {V A B : Type}

/-- Number of addresses reserved per tag. -/
def stride (n : ℕ) := (n+1)*(n+1)

/-- Number of words reserved per bank of one-word entries. -/
def span (n : ℕ) := 32 * (n+1)^2

abbrev Addr (n : ℕ) := Fin (span n)

theorem span_eq (n : ℕ) : span n = 32 * stride n := by
  rw [span,pow_two,stride]

theorem span_mono : Monotone span := by
  intro a b h
  rw [span_eq,span_eq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h))

/-- An offset can be used unchanged in any larger bank. -/
def widen {r : ℕ} (h : span n ≤ r) : Addr n ↪ Fin r :=
  ⟨Fin.castLE h,fun _ _ e => Fin.ext (congrArg (@Fin.val r) e)⟩

@[simp] theorem widen_val {r : ℕ} (h : span n ≤ r) (a : Addr n) :
    (widen h a).val = a.val := rfl

def root (n : ℕ) : Fin n ↪ Fin n := Embedding.refl _

/-- Restriction does not renumber the child vertices. -/
def restrict (name : V ↪ Fin n) (P : V → Prop) : Subtype P ↪ Fin n :=
  ⟨fun v => name v.val, fun _ _ h => Subtype.ext (name.injective h)⟩

@[simp] theorem restrict_apply (name : V ↪ Fin n) (P : V → Prop) (v : Subtype P) :
    restrict name P v = name v.val := rfl

private theorem slot_lt {d i j x : ℕ} (h : i < j) (hx : x < d) :
    i*d+x < j*d := by
  calc
    _ < i*d+d := Nat.add_lt_add_left hx _
    _ = (i+1)*d := (Nat.succ_mul _ _).symm
    _ ≤ j*d := Nat.mul_le_mul_right d h

private theorem slot_eq {d i j x y : ℕ} (hx : x < d) (hy : y < d)
    (h : i*d+x = j*d+y) : i = j ∧ x = y := by
  rcases lt_trichotomy i j with hi|rfl|hj
  · have := slot_lt hi hx
    omega
  · exact ⟨rfl,Nat.add_left_cancel h⟩
  have := slot_lt hj hy
  omega

def digit (name : V ↪ Fin n) : V ↪ Fin (stride n) where
  toFun v := ⟨(name v).val, by
    have h := slot_lt (Nat.zero_lt_succ n) (Nat.lt_succ_of_lt (name v).isLt)
    simpa [stride] using h⟩
  inj' _ _ h := name.injective (Fin.ext (congrArg (@Fin.val (stride n)) h))

def digits (name : V ↪ Fin n) : (V × V) ↪ Fin (stride n) where
  toFun a := ⟨(name a.1).val*(n+1)+(name a.2).val,
    slot_lt (Nat.lt_succ_of_lt (name a.1).isLt) (Nat.lt_succ_of_lt (name a.2).isLt)⟩
  inj' a b h := by
    obtain ⟨hu,hv⟩ := slot_eq (i := (name a.1).val) (j := (name b.1).val)
      (Nat.lt_succ_of_lt (name a.2).isLt) (Nat.lt_succ_of_lt (name b.2).isLt)
      (congrArg Fin.val h)
    exact Prod.ext (name.injective (Fin.ext hu)) (name.injective (Fin.ext hv))

/-- The maximum index bound also covers both multiplications and
the additions in the address of a tagged pair. -/
theorem intermediate_bounds (x y : Fin n) (t : Fin 32) :
    n+1 < span n ∧ stride n < span n ∧ x.val*(n+1) < span n ∧
    x.val*(n+1)+y.val < span n ∧ t.val*stride n < span n ∧
    t.val*stride n + (x.val*(n+1)+y.val) < span n := by
  have hp : x.val*(n+1)+y.val < stride n :=
    slot_lt (Nat.lt_succ_of_lt x.isLt) (Nat.lt_succ_of_lt y.isLt)
  have hs := slot_lt t.isLt hp
  have hd : n+1 ≤ stride n :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [span_eq]
  omega

/-- A layout assigns a tag and a payload to each key. -/
abbrev Layout (n t : ℕ) (A : Type) := A ↪ Fin t × Fin (stride n)

namespace Layout
variable {s t : ℕ}

def single (f : A ↪ Fin (stride n)) : Layout n 1 A where
  toFun x := (0,f x)
  inj' _ _ h := f.injective (congrArg Prod.snd h)

def sum (f : Layout n s A) (g : Layout n t B) : Layout n (s+t) (A ⊕ B) where
  toFun
    | .inl x => (⟨(f x).1.val, by omega⟩,(f x).2)
    | .inr y => (⟨(g y).1.val+s, by omega⟩,(g y).2)
  inj' := by
    rintro (x|x) (y|y) h <;> obtain ⟨hi,hp⟩ := Prod.mk.inj h <;>
      replace hi := congrArg Fin.val hi <;> simp only at hi
    · exact congrArg Sum.inl (f.injective (Prod.ext (Fin.ext hi) hp))
    · omega
    · omega
    · exact congrArg Sum.inr (g.injective (Prod.ext (Fin.ext (Nat.add_right_cancel hi)) hp))

def nullable (f : Layout n t A) : Layout n (1+t) (Option A) where
  toFun
    | none => (⟨0,by omega⟩,⟨0,by unfold stride; exact Nat.mul_pos (by omega) (by omega)⟩)
    | some x => (⟨(f x).1.val+1,by omega⟩,(f x).2)
  inj' := by
    rintro (_|x) (_|y) h
    · rfl
    all_goals
      obtain ⟨hi,hp⟩ := Prod.mk.inj h
      replace hi := congrArg Fin.val hi
      simp only at hi
    · omega
    · omega
    · exact congrArg some (f.injective (Prod.ext (Fin.ext (Nat.succ.inj hi)) hp))

/-- A block of t consecutive tags starting at b. -/
def place (f : Layout n t A) (b : ℕ) (h : b+t ≤ 32) : A ↪ Addr n where
  toFun x := ⟨((f x).1.val+b)*stride n+(f x).2.val, by
    rw [span_eq]
    exact slot_lt (by omega) (f x).2.isLt⟩
  inj' x y he := by
    obtain ⟨ht,hp⟩ := slot_eq (i := (f x).1.val+b) (j := (f y).1.val+b)
      (f x).2.isLt (f y).2.isLt (congrArg Fin.val he)
    exact f.injective (Prod.ext (Fin.ext (Nat.add_right_cancel ht)) (Fin.ext hp))

theorem place_bounds (f : Layout n t A) (b : ℕ) (h : b+t ≤ 32) (x : A) :
    b*stride n ≤ (place f b h x).val ∧ (place f b h x).val < (b+t)*stride n := by
  exact ⟨(Nat.mul_le_mul_right _ (Nat.le_add_left b (f x).1.val)).trans
    (Nat.le_add_right _ _),slot_lt (by omega) (f x).2.isLt⟩

end Layout

variable (name : V ↪ Fin n)

/-- Two sentinel tags precede the keys, for empty marks and roots. -/
def vertex : V ↪ Addr n := Layout.place (Layout.single (digit name)) 2 (by decide)

def pair : (V × V) ↪ Addr n := Layout.place (Layout.single (digits name)) 3 (by decide)

def nodeLayout : Layout n 4 (Node V) :=
  let v := Layout.single (digit name)
  Layout.nullable (Layout.nullable (Layout.sum v v))

def node : Node V ↪ Addr n := Layout.place (nodeLayout name) 4 (by decide)

@[simp] theorem vertex_val (v : V) :
    (vertex name v).val = 2*stride n+(name v).val := rfl

@[simp] theorem pair_val (x y : V) :
    (pair name (x,y)).val = 3*stride n+((name x).val*(n+1)+(name y).val) := rfl

@[simp] theorem source_val : (node name source).val = 4*stride n := rfl
@[simp] theorem sink_val : (node name sink).val = 5*stride n := rfl
@[simp] theorem orig_val (v : V) :
    (node name (orig v)).val = 6*stride n+(name v).val := rfl
@[simp] theorem gate_val (v : V) :
    (node name (gate v)).val = 7*stride n+(name v).val := rfl

section Net
variable [Fintype V] (G : V → V → Prop)

/-- The arc payload uses just the two endpoint names. -/
def wireLayout : Layout n 5 (Edge G) :=
  let v := Layout.single (digit name)
  let a := Layout.single ((⟨Subtype.val,Subtype.val_injective⟩ : ↥(edges G) ↪ V × V).trans
    (digits name))
  Layout.sum v (Layout.sum v (Layout.sum a (Layout.sum v v)))

def wire : Edge G ↪ Addr n := Layout.place (wireLayout name G) 8 (by decide)

private def signed (A : Type) : Dart A ↪ A ⊕ A where
  toFun
    | (false,a) => .inl a
    | (true,a) => .inr a
  inj' := by rintro ⟨_|_,a⟩ ⟨_|_,b⟩ h <;> cases h <;> rfl

def dartLayout : Layout n 10 (Dart (Edge G)) :=
  (signed _).trans (Layout.sum (wireLayout name G) (wireLayout name G))

def dart : Dart (Edge G) ↪ Addr n := Layout.place (dartLayout name G) 13 (by decide)

/-- Disjointness also holds across the five classes of keys. -/
abbrev Key := V ⊕ (V × V) ⊕ Node V ⊕ Edge G ⊕ Dart (Edge G)

def keyLayout : Layout n 21 (Key G) :=
  Layout.sum (Layout.single (digit name)) (Layout.sum (Layout.single (digits name))
    (Layout.sum (nodeLayout name) (Layout.sum (wireLayout name G) (dartLayout name G))))

def key : Key G ↪ Addr n := Layout.place (keyLayout name G) 2 (by decide)

@[simp] theorem key_vertex (v : V) : key name G (.inl v) = vertex name v := rfl
@[simp] theorem key_pair (p : V × V) : key name G (.inr (.inl p)) = pair name p := rfl
@[simp] theorem key_node (x : Node V) :
    key name G (.inr (.inr (.inl x))) = node name x := rfl
@[simp] theorem key_wire (e : Edge G) :
    key name G (.inr (.inr (.inr (.inl e)))) = wire name G e := rfl
@[simp] theorem key_dart (d : Dart (Edge G)) :
    key name G (.inr (.inr (.inr (.inr d)))) = dart name G d := rfl

theorem key_bounds (x : Key G) :
    2*stride n ≤ (key name G x).val ∧ (key name G x).val < 23*stride n :=
  Layout.place_bounds (keyLayout name G) 2 _ x

/-- One register can hold a mark, including its predecessor dart. -/
def mark : Option (Option (Dart (Edge G))) ↪ Addr n :=
  let put : Dart (Edge G) ↪ Key G :=
    ⟨fun d => .inr (.inr (.inr (.inr d))),by intro x y h; cases h; rfl⟩
  put.optionMap.optionMap.trans
    (Layout.place (Layout.nullable (Layout.nullable (keyLayout name G))) 0 (by decide))

@[simp] theorem unmarked_val : (mark name G none).val = 0 := by
  change 0 * stride n + 0 = 0
  simp

@[simp] theorem marked_root_val : (mark name G (some none)).val = stride n := by
  change 1 * stride n + 0 = stride n
  simp

@[simp] theorem marked_dart (d : Dart (Edge G)) :
    mark name G (some (some d)) = dart name G d := rfl

@[simp] theorem wire_source_val (v : V) :
    (wire name G (.inl v)).val = 8 * stride n + (name v).val := rfl
@[simp] theorem wire_forbid_val (v : V) :
    (wire name G (.inr (.inl v))).val = 9 * stride n + (name v).val := rfl
@[simp] theorem wire_arc_val (e : ↥(edges G)) :
    (wire name G (.inr (.inr (.inl e)))).val =
    10 * stride n + ((name e.val.1).val*(n+1)+(name e.val.2).val) := rfl
@[simp] theorem wire_gate_val (v : V) :
    (wire name G (.inr (.inr (.inr (.inl v))))).val =
    11 * stride n + (name v).val := rfl
@[simp] theorem wire_terminal_val (v : V) :
    (wire name G (.inr (.inr (.inr (.inr v))))).val =
    12 * stride n + (name v).val := rfl

theorem dart_val (b : Bool) (e : Edge G) :
    (dart name G (b,e)).val =
    (wire name G e).val + (if b then 10 else 5) * stride n := by
  cases b
  · change ((wireLayout name G e).1.val + 13) * stride n + (wireLayout name G e).2.val =
      ((wireLayout name G e).1.val + 8) * stride n + (wireLayout name G e).2.val + 5 * stride n
    rw [Nat.add_mul,Nat.add_mul]
    omega
  · change ((wireLayout name G e).1.val + 5 + 13) * stride n + (wireLayout name G e).2.val =
      ((wireLayout name G e).1.val + 8) * stride n + (wireLayout name G e).2.val + 10 * stride n
    simp only [Nat.add_mul]
    omega

end Net

section Children

variable (P : V → Prop)

@[simp] theorem vertex_restrict (v : Subtype P) :
    vertex (restrict name P) v = vertex name v.val := rfl

@[simp] theorem pair_restrict (p : Subtype P × Subtype P) :
    pair (restrict name P) p = pair name (p.1.val,p.2.val) := rfl

def liftNode : Node (Subtype P) → Node V :=
  Option.map (Option.map (Sum.map Subtype.val Subtype.val))

@[simp] theorem node_restrict (x : Node (Subtype P)) :
    node (restrict name P) x = node name (liftNode P x) := by
  rcases x with _ | _ | v | v <;> rfl

variable [Fintype V] [Fintype (Subtype P)] (G : V → V → Prop)
  (H : Subtype P → Subtype P → Prop) (sub : ∀ u v, H u v → G u.val v.val)

/-- This also applies when arcs have been disabled. Membership proofs erase. -/
def liftWire : Edge H → Edge G
  | .inl v => .inl v.val
  | .inr (.inl v) => .inr (.inl v.val)
  | .inr (.inr (.inl e)) => .inr (.inr (.inl ⟨(e.val.1.val,e.val.2.val),by
      have he : H e.val.1 e.val.2 := by simpa [edges] using e.property
      simpa [edges] using sub _ _ he⟩))
  | .inr (.inr (.inr (.inl v))) => .inr (.inr (.inr (.inl v.val)))
  | .inr (.inr (.inr (.inr v))) => .inr (.inr (.inr (.inr v.val)))

theorem wire_restrict (e : Edge H) :
    wire (restrict name P) H e = wire name G (liftWire P G H sub e) := by
  rcases e with v|v|e|v|v <;> rfl

theorem dart_restrict (d : Dart (Edge H)) :
    dart (restrict name P) H d = dart name G (d.1,liftWire P G H sub d.2) := by
  obtain ⟨b,e⟩ := d
  apply Fin.ext
  simp only [dart_val,wire_restrict name P G H sub]

end Children

section Banks

variable {K W I S : Type} (p : K ↪ Addr n)

/-- A bank gives the memory contents at the available physical offsets. -/
abbrev Bank (n : ℕ) (W : Type) := Addr n → W

def lookup (m : Bank n W) (k : K) : W := m (p k)

def write (m : Bank n W) (k : K) (x : W) : Bank n W := update m (p k) x

theorem write_other (m : Bank n W) (k : K) (x : W) (a : Addr n) (h : a ≠ p k) :
    write p m k x a = m a := update_of_ne h _ _

/-- Reading the view after a physical write agrees at every typed key. -/
theorem lookup_write [DecidableEq K] (m : Bank n W) (k : K) (x : W) :
    lookup p (write p m k x) = update (lookup p m) k x := by
  funext j
  by_cases h : j = k
  · subst j; simp [lookup,write]
  rw [update_of_ne h]
  exact write_other p m k x _ (p.injective.ne h)

/-- A bank may in turn occupy a block of a larger physical memory. -/
theorem bank_write {J : Type} [DecidableEq J] (block : Addr n ↪ J)
    (ram : J → W) (k : K) (x : W) :
    (update ram (block (p k)) x) ∘ block = write p (ram ∘ block) k x := by
  funext a
  by_cases h : a = p k
  · simp [h,write]
  simp only [comp_apply,update_of_ne (block.injective.ne h),write_other p _ _ _ _ h]

theorem lookup_global [DecidableEq K] {J : Type} [DecidableEq J] (block : Addr n ↪ J)
    (ram : J → W) (k : K) (x : W) :
    lookup p ((update ram (block (p k)) x) ∘ block) = update (lookup p (ram ∘ block)) k x := by
  rw [bank_write,lookup_write]

/-- Distinct banks of keys may also share an array when their offsets are disjoint. -/
theorem lookup_separate (q : A ↪ Addr n) (sep : ∀ k a, p k ≠ q a)
    (m : Bank n W) (a : A) (x : W) :
    lookup p (write q m a x) = lookup p m :=
  funext fun k => write_other q m a x _ (sep k a)

/-- The representation relation allows the stored words and the logical
values to differ, as with a parent mark stored in a single word. -/
def Represents (encode : A ↪ W) (m : Bank n W) (t : K → A) :=
  ∀ k, lookup p m k = encode (t k)

namespace Represents
variable {p : K ↪ Addr n} {encode : A ↪ W} {m : Bank n W} {t : K → A}

theorem read_iff (h : Represents p encode m t) (k : K) (x : A) :
    lookup p m k = encode x ↔ t k = x := by
  rw [h k,encode.injective.eq_iff]

theorem store [DecidableEq K] (h : Represents p encode m t) (k : K) (x : A) :
    Represents p encode (write p m k (encode x)) (update t k x) := by
  intro j
  rw [lookup_write]
  by_cases e : j = k
  · simp [e]
  rw [update_of_ne e,update_of_ne e,h j]

end Represents

/-- One write per listed key, with no precondition on the memory. -/
def tabulate (m : Bank n W) (L : List K) (f : K → W) : Code (Bank n W) :=
  Code.back (fun k r => write p r k (f k)) m L

theorem tabulate_time (m : Bank n W) (L : List K) (f : K → W) :
    (tabulate p m L f).time = 2*L.length+1 := Code.time_back _ _ _

theorem tabulate_lookup (m : Bank n W) (L : List K) (f : K → W) (k : K) (hk : k ∈ L) :
    lookup p (tabulate p m L f).val k = f k := by
  rw [tabulate,Code.val_back]
  induction L with
  | nil => contradiction
  | cons j L ih =>
    rw [List.foldr_cons]
    by_cases h : k = j
    · simp [lookup,write,h]
    unfold lookup
    rw [write_other _ _ _ _ _ (p.injective.ne h)]
    exact ih ((List.mem_cons.mp hk).resolve_left h)

theorem tabulate_outside (m : Bank n W) (L : List K) (f : K → W) (a : Addr n)
    (ha : ∀ k ∈ L, a ≠ p k) : (tabulate p m L f).val a = m a := by
  rw [tabulate,Code.val_back]
  induction L with
  | nil => rfl
  | cons k L ih =>
    rw [List.foldr_cons,write_other _ _ _ _ _ (ha k (List.mem_cons_self ..))]
    exact ih (fun j hj => ha j (List.mem_cons_of_mem _ hj))

theorem tabulate_represents (m : Bank n W) (L : List K) (all : ∀ k, k ∈ L)
    (encode : A ↪ W) (t : K → A) :
    Represents p encode (tabulate p m L (encode ∘ t)).val t :=
  fun k => tabulate_lookup p m L _ k (all k)

/-- A scan step can read a word, change it, and update a separate accumulator.
The address may occur repeatedly in the input. -/
def touch [DecidableEq K] (atKey : I → K) (step : S → I → W → S × W)
    (z : S × (K → W)) (i : I) : S × (K → W) :=
  let k := atKey i
  let r := step z.1 i (z.2 k)
  (r.1,update z.2 k r.2)

theorem scan_refines [DecidableEq K] (atKey : I → K) (step : S → I → W → S × W)
    (L : List I) (s : S) (m : Bank n W) :
    let a := Code.scan (touch (p ∘ atKey) step) L (s,m)
    let b := Code.scan (touch atKey step) L (s,lookup p m)
    (a.val.1,lookup p a.val.2) = b.val ∧ a.time = b.time := by
  simp only [Code.val_scan,Code.time_scan,and_true]
  induction L generalizing s m with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldl_cons,List.foldl_cons]
    let r := step s i (lookup p m (atKey i))
    have h := ih r.1 (write p m (atKey i) r.2)
    rw [lookup_write] at h
    exact h

end Banks

/-- A materialized bit takes one word. -/
def bit (n : ℕ) : Bool ↪ Addr n where
  toFun b := ⟨if b then 1 else 0, by
    have hp : 0 < stride n := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    rw [span_eq]
    split <;> omega⟩
  inj' := by rintro (_|_) (_|_) h <;> cases h <;> rfl

theorem read_mask [Fintype V] (m : Bank n (Addr n)) (X : Mask V)
    (h : Represents (vertex name) (bit n) m X) (v : V) :
    lookup (vertex name) m v = bit n true ↔ v ∈ read X := by
  rw [h.read_iff,mem_read]

theorem tab_refines [DecidableEq V] (d : Data V) (hd : d.Valid) {W : Type}
    (m : Bank n W) (encode : A ↪ W) (default : A) (f : V → A) :
    let z := tabulate (vertex name) m d.vs (encode ∘ f)
    Represents (vertex name) encode z.val (d.tab default f).val ∧ z.time = (d.tab default f).time := by
  simp only [hd.tab,tabulate_time,Data.time_tab,and_true]
  exact tabulate_represents _ _ _ hd.verts.all _ _

theorem materialize_refines [DecidableEq V] (d : Data V) (hd : d.Valid)
    (m : Bank n (Addr n)) (X : Mask V) :
    let z := tabulate (vertex name) m d.vs (bit n ∘ X)
    Represents (vertex name) (bit n) z.val (d.materialize X).val ∧ z.time = (d.materialize X).time :=
  tab_refines name d hd m (bit n) false X

end DFVS.RamAddress
