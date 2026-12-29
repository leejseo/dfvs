import Induce
import DFVS.RamRecStorage

/-!
# Inherited addresses along the recursive control trace

Stack indices carry the type of the current vertex set. Each frame
extends a vertex of the current child to the parent by forgetting its
membership proof. The key is a specification of the inherited word,
not a stack traversal required of the RAM.
-/
namespace DFVS.Flat.Keys
open Indexed RecControl
variable {R V : Type} {cap lim i n : ℕ} {a : R → ℕ}

/-- A key at the root, restricted along the current branch. -/
def key (a : R → ℕ) : {V : Type} → Stack R V → V → ℕ
  | _, .base, x => a x
  | _, .left _ _ s, x => key a s x.val
  | _, .right _ _ s, x => key a s x.val

theorem left (a : R → ℕ) (p : Parent V) (b : RecControl.Task p.R) (s : Stack R V) :
    key a (.left p b s) = @Induce.childKey V p.task.ty (key a s) p.plan.A := rfl

theorem right (a : R → ℕ) (p : Parent V) (x : Answer p.L) (s : Stack R V) :
    key a (.right p x s) = @Induce.childKey V p.task.ty (key a s) p.plan.B := rfl

structure Names (a : V → ℕ) (cap : ℕ) : Prop where
  inj : Function.Injective a
  lt : ∀ x, a x < cap

theorem inherited (ha : Names a cap) (s : Stack R V) : Names (key a s) cap := by
  induction s with
  | base => exact ha
  | left p b s ih | right p b s ih =>
    exact ⟨fun _ _ h => Subtype.ext (ih.inj h),fun x => ih.lt x.val⟩

private theorem words_lt {b : V → ℕ} (h : Names b cap) (es : List (V × V)) :
    ∀ x ∈ Induce.words b es, x < cap := by
  induction es with
  | nil => simp [Induce.words]
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    simp only [Induce.words,List.mem_cons]
    rintro _ (rfl | rfl | he)
    · exact h.lt _
    · exact h.lt _
    exact ih _ he

/-- Record bounds for a graph under the inherited names. -/
structure Records (b : V → ℕ) (cap lim : ℕ) (d : Indexed.Data V) : Prop where
  names : Names b cap
  volume : d.vol ≤ lim
  words : ∀ x ∈ Induce.pack b d, x < cap
  length : (Induce.pack b d).length ≤ 2*(lim-1)

theorem records (ha : Names a cap) (s : Stack R V) {d : Indexed.Data V}
    (hd : d.vol ≤ lim) : Records (key a s) cap lim d := by
  have h := inherited ha s
  refine ⟨h,hd,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hv|he
    · exact words_lt h (Induce.diag d.vs) _ hv
    exact words_lt h d.es _ he
  rw [Induce.length_pack]
  unfold Indexed.Data.vol at hd
  omega

/-- The graph and its lists are unchanged by the certificate carried
by the actual child task. -/
theorem child_data (t : RecControl.Task V) (A : Mask V) (k : ℕ) :
    (t.child A k).d = (@Indexed.Data.induce V t.ty t.d A).val := by
  change (t.induce A).val.val = _
  rw [RecControl.Task.induce,(Code.certify_spec _ _ _).1]

theorem child_pack (t : RecControl.Task V) (b : V → ℕ) (A : Mask V) (k : ℕ) :
    Induce.pack (@Induce.childKey V t.ty b A) (t.child A k).d =
      @Induce.result V t.ty b t.d A := by
  rw [child_data]
  rfl

theorem child_records (t : RecControl.Task V) (b : V → ℕ) (A : Mask V) (k : ℕ) :
    let c := @Induce.childKey V t.ty b A
    let d := (t.child A k).d
    Induce.vertices c d = Induce.words b ((Induce.diag t.d.vs).filter (Induce.chosen A)) ∧
    Induce.arcs c d = Induce.words b (t.d.es.filter (Induce.chosen A)) := by
  rw [child_data]
  exact ⟨@Induce.induced_vertices V t.ty b t.d A,@Induce.induced_arcs V t.ty b t.d A⟩

variable {t : RecControl.Task V} {p : Parent V} {l : RecControl.Task p.L}
  {r : RecControl.Task p.R} {s : Stack R V}

/-- The two task arrays at a fork are those of stable restriction. The
saved left answer has no effect on the keys of the right child. -/
theorem fork_arrays (a : R → ℕ) (s : Stack R V) (h : branch t = .fork p l r)
    (x : Answer p.L) :
    Induce.pack (key a (.left p r s)) l.d = @Induce.result V t.ty (key a s) t.d p.plan.A ∧
    Induce.pack (key a (.right p x s)) r.d = @Induce.result V t.ty (key a s) t.d p.plan.B := by
  unfold branch at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  rw [left,right]
  exact ⟨child_pack _ _ _ _,child_pack _ _ _ _⟩

/-- A pending sibling retains exactly the right restriction until the
controller switches to it. -/
private def Waiting : {V : Type} → Stack R V → Prop
  | _, .base => True
  | _, .left p b s =>
    b.d = (p.task.child p.plan.B p.plan.budget).d ∧ Waiting s
  | _, .right _ _ s => Waiting s

private def Saved : Machine R → Prop
  | .enter _ s => Waiting s
  | .ret _ s => Waiting s
  | .done _ => True

private theorem saved (root : RecControl.Task R) (i : ℕ) :
    Saved (tick^[i] (start root)) := by
  induction i with
  | zero => trivial
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize tick^[i] (start root) = z at ih ⊢
    cases z with
    | done => trivial
    | ret x s =>
      cases s with
      | base => trivial
      | left => exact ih.2
      | right => exact ih
    | enter t s =>
      rw [tick]
      cases he : branch t with
      | leaf => exact ih
      | fork p l r =>
        unfold branch at he
        split at he
        · contradiction
        split at he
        · contradiction
        split at he
        · contradiction
        cases he
        exact ⟨rfl,ih⟩

def Frames (a : R → ℕ) (cap lim : ℕ) : {V : Type} → Stack R V → Prop
  | _, .base => True
  | _, .left p r s =>
    Records (key a s) cap lim p.task.d ∧
    (∀ x : Answer p.L, Records (key a (.right p x s)) cap lim r.d ∧
      Induce.pack (key a (.right p x s)) r.d =
        @Induce.result _ p.task.ty (key a s) p.task.d p.plan.B) ∧ Frames a cap lim s
  | _, .right p _ s => Records (key a s) cap lim p.task.d ∧ Frames a cap lim s

private theorem frames (ha : Names a cap) (hf : s.Fits lim) (hw : Waiting s) :
    Frames a cap lim s := by
  induction s with
  | base => trivial
  | left p b s ih =>
    obtain ⟨hp,hb,hs⟩ := hf
    obtain ⟨hd,hw⟩ := hw
    refine ⟨records ha s hp,fun x => ⟨records ha _ hb,?_⟩,ih hs hw⟩
    rw [right,hd,child_pack]
  | right p x s ih =>
    exact ⟨records ha s hf.1,ih hf.2 hw⟩

/-- At an entry this includes the current graph. At a return it includes
the key domain of the answer. All saved graphs are covered in both cases. -/
def Valid (a : R → ℕ) (cap lim : ℕ) : Machine R → Prop
  | .enter t s => Records (key a s) cap lim t.d ∧ Frames a cap lim s
  | .ret _ s => Names (key a s) cap ∧ Frames a cap lim s
  | .done _ => Names a cap

theorem reachable (root : RecControl.Task R) (ha : Names a cap) (i : ℕ) :
    Valid a cap root.d.vol (tick^[i] (start root)) := by
  have hf := fits root i
  have hs := saved root i
  generalize tick^[i] (start root) = z at hf hs ⊢
  cases z with
  | enter t s => exact ⟨records ha s hf.1,frames ha hf.2 hs⟩
  | ret x s => exact ⟨inherited ha s,frames ha hf hs⟩
  | done => exact ha

theorem numbered (root : RecControl.Task (Fin n)) (i : ℕ) :
    Valid Fin.val n root.d.vol (tick^[i] (start root)) :=
  reachable root ⟨fun _ _ h => Fin.ext h,fun v => v.isLt⟩ i

theorem current (root : RecControl.Task R) (ha : Names a cap)
    (he : tick^[i] (start root) = .enter t s) :
    Records (key a s) cap root.d.vol t.d := by
  have h := reachable root ha i
  rw [he] at h
  exact h.1

/-- One width for all restriction calls in the trace. The input position
uses the root mask capacity and the output follows the current graph. -/
def width (cap lim : ℕ) := Induce.width cap (2*(lim-1))

theorem numbered_width (root : RecControl.Task (Fin n)) :
    width n root.d.vol ≤ root.d.vol.log2+4 := by
  have hn : root.d.vs.length = n := root.hd.verts.length.trans (Fintype.card_fin _)
  have hn' : n ≤ root.d.vol := by unfold Indexed.Data.vol; omega
  have hm : root.d.vol < 2^(root.d.vol.log2+1) :=
    (Nat.log2_lt (Nat.succ_ne_zero _)).mp (Nat.lt_succ_self _)
  unfold width Induce.width
  apply Nat.succ_le_of_lt
  apply (Nat.log2_lt (Nat.succ_ne_zero _)).mpr
  rw [show root.d.vol.log2+4 = (root.d.vol.log2+1)+3 by omega,pow_add]
  omega

/-- Both child arrays, in controller order, together with the actual
instruction runs and the frame condition. The second invocation can
start at the first child's end before the left answer is known. -/
def Output (a : R → ℕ) (cap lim : ℕ) (s : Stack R V) (t : RecControl.Task V)
    (p : Parent V) (l : RecControl.Task p.L) (r : RecControl.Task p.R)
    (M : Induce.Mem) : Prop :=
  let _ := t.ty
  let b := key a s
  let leftWords := Induce.pack (key a (.left p r s)) l.d
  let j := 2*cap+(Induce.pack b t.d).length
  let w := width cap lim
  ∃ N P, Induce.Produces w M N b t.d p.plan.A (2*cap) j 0 ∧
    Induce.Produces w N P b t.d p.plan.B (2*cap) (j+leftWords.length) cap ∧
    ∀ x : Answer p.L, Induce.Writes M j
      (leftWords ++ Induce.pack (key a (.right p x s)) r.d) P

theorem run_children (root : RecControl.Task R) (ha : Names a cap)
    (he : tick^[i] (start root) = .enter t s) (hf : branch t = .fork p l r)
    {M : Induce.Mem}
    (hA : ∀ v, M (key a s v) = (p.plan.A v).toNat)
    (hB : ∀ v, M (key a s v + cap) = (p.plan.B v).toNat)
    (hr : Cslib.WordRAM.Block.HoldsList (2*cap) (Induce.pack (key a s) t.d) M) :
    Output a cap root.d.vol s t p l r M := by
  let _ := t.ty
  have hc := current root ha he
  have ma : Induce.Marks M (key a s) p.plan.A 0 (2*cap) := by
    refine ⟨fun v => ?_,hA⟩
    have := hc.names.lt v
    omega
  have mb : Induce.Marks M (key a s) p.plan.B cap (2*cap) := by
    refine ⟨fun v => ?_,hB⟩
    have := hc.names.lt v
    omega
  let L := (Induce.pack (key a s) t.d).length
  have hl : L ≤ 2*(root.d.vol-1) := hc.length
  have hw : Cslib.WordRAM.Fits (width cap root.d.vol) (2*cap+L+2*L) :=
    (Induce.room cap (2*(root.d.vol-1))).of_le (by omega)
  obtain ⟨N,P,hN,hP,hwrites⟩ := Induce.children t.d p.plan ma mb hr le_rfl hw
  refine ⟨N,P,hN,?_,fun x => ?_⟩
  · rw [(fork_arrays a s hf none).1]
    exact hP
  · rw [(fork_arrays a s hf x).1,(fork_arrays a s hf x).2]
    exact hwrites

theorem run_numbered {s : Stack (Fin n) V} (root : RecControl.Task (Fin n))
    (he : tick^[i] (start root) = .enter t s) (hf : branch t = .fork p l r)
    {M : Induce.Mem}
    (hA : ∀ v, M (key Fin.val s v) = (p.plan.A v).toNat)
    (hB : ∀ v, M (key Fin.val s v + n) = (p.plan.B v).toNat)
    (hr : Cslib.WordRAM.Block.HoldsList (2*n) (Induce.pack (key Fin.val s) t.d) M) :
    Output Fin.val n root.d.vol s t p l r M :=
  run_children root ⟨fun _ _ h => Fin.ext h,fun v => v.isLt⟩ he hf hA hB hr

end DFVS.Flat.Keys
