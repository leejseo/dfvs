import DFVS.Accounting
import DFVS.Network

/-! Relating the scan charge to the size of the split networks visited by
the tree. A residual traversal scans every node and both arc orientations.
Work for the two finite filters is bounded via the actual search pool. -/
namespace DFVS
open Finset Cut Cut.Net
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cutVisits (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :=
  let r := smallSides G W S T U p
  let paths := pathSearches G W S T U p (2*p) ∅ ∅
  let size := Fintype.card V + Compression.arcCount G
  let wires := Fintype.card (Edge G)
  let nodes := Fintype.card (Node V)
  (paths + 4*r.calls)*(nodes+2*wires) +
    ((r.family.card+1)^2 + (r.family.card*2^p+1)^2 + (p+2)^2)*size

theorem cutVisits_le [Nonempty V] (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :
    cutVisits G W S T U p ≤ 12 *
      (scans p (smallSides G W S T U p) * (Fintype.card V + Compression.arcCount G)) := by
  let n := Fintype.card V
  let m := Compression.arcCount G
  let r := smallSides G W S T U p
  have hn : 0 < n := Fintype.card_pos
  have he : (edges G).card = m := rfl
  have size : Fintype.card (Node V) + 2*Fintype.card (Edge G) ≤ 12*(n+m) := by
    rw [node_count,edge_count,he]
    change 2*n + 2 + 2*(m + 4*n) ≤ _
    omega
  have paths := pathSearches_le (G := G) (W := W) (S := S) (T := T) (U := U) (p := p)
    (I := ∅) (D := ∅) (2*p)
  rw [search_eq] at paths
  have hc : pathSearches G W S T U p (2*p) ∅ ∅ + 4*r.calls ≤ (r.calls+1)*(p+5) := by
    refine (Nat.add_le_add_right paths (4*r.calls)).trans ?_
    change r.calls * (p+1) + 4*r.calls ≤ _
    rw [mul_comm 4,← mul_add]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  let other := (r.family.card+1)^2 + (r.family.card*2^p+1)^2 + (p+2)^2
  have hr := Nat.mul_le_mul hc size
  refine (Nat.add_le_add hr (Nat.le_mul_of_pos_left (other*(n+m)) (by decide : 0 < 12))).trans_eq ?_
  change (r.calls+1)*(p+5)*(12*(n+m)) + 12*(other*(n+m)) = 12*(scans p r*(n+m))
  unfold scans other
  ring

theorem family_inputs (G : V → V → Prop) (W S T : Finset V) (s d : ℕ) :
    (∑ R ∈ gateSides G W S T (d+s), ((R ∩ T).powersetCard s).card) ≤
      (smallSides G W S T ∅ (d+s)).family.card * 2^(d+s) := by
  let K := gateSides G W S T (d+s)
  have hc : K.card ≤ (smallSides G W S T ∅ (d+s)).family.card := by
    unfold K
    rw [gateSides_eq_filter]
    exact (card_filter_le _ _).trans card_image_le
  refine (sum_le_card_nsmul _ _ (2^(d+s)) ?_).trans ?_
  · intro R hR
    have h := (mem_gateSides.mp hR).2.1
    rw [price_eq,inter_comm] at h
    rw [card_powersetCard]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [nsmul_eq_mul,Nat.cast_id]
    exact Nat.mul_le_mul_right _ hc

end DFVS

namespace DFVS
open Finset Cut Cut.Net
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {h b : ℕ}

/-- The visit account uses the same flow-based side search as the filters.
Each query reserves three traversal bounds for construction and both
incidence tables, and one for the reverse search. Each path search costs
another traversal bound. The remaining terms are the comparison
and bookkeeping allowances on this residual graph. -/
def treeCharge (G : V → V → Prop) (p : ℕ) (r : SearchResult V) (paths : ℕ) :=
  let size := Fintype.card V + Compression.arcCount G
  let wires := Fintype.card (Edge G)
  let nodes := Fintype.card (Node V)
  (paths + 4*r.calls)*(nodes+2*wires) +
    ((r.family.card+1)^2 + (r.family.card*2^p+1)^2 + (p+2)^2)*size

def activeVisits (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :=
  let r := activeSides G W S T U p
  let paths := pathSearches G W S T U p (2*p) ∅ ∅
  treeCharge G p r paths

theorem activeVisits_eq (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :
    activeVisits G W S T U p = cutVisits G W S T U p := by
  unfold activeVisits cutVisits
  rw [activeSides_eq]
  rfl

theorem activeVisits_le [Nonempty V] (G : V → V → Prop) (C W S T U : Finset V) (p : ℕ) :
    activeVisits (residual G C) W S T U p ≤ 12 *
      (scans p (activeSides (residual G C) W S T U p) *
        (Fintype.card V + Compression.arcCount G)) := by
  rw [activeVisits_eq,activeSides_eq]
  apply le_trans (cutVisits_le ..)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Cycle.live_count_le G C) _))

/-- One traversal supplies the family, the number of queries and the number
of path searches. Only the family is passed on to the two filters. -/
def measuredSides (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :
    Finset (Finset V) × ℕ :=
  let tree := countedSearch G W S T U p (2*p) ∅ ∅
  (tree.1.family,treeCharge G p tree.1 tree.2)

theorem measuredSides_eq (G : V → V → Prop) (W S T U : Finset V) (p : ℕ) :
    measuredSides G W S T U p =
    ((activeSides G W S T U p).family,activeVisits G W S T U p) := by
  unfold measuredSides
  rw [countedSearch_eq]
  rfl

def measuredFilter (G : V → V → Prop) (W C L U : Finset V) (p : ℕ) :=
  let r := measuredSides (residual G C) W L ∅ U p
  (filterBoundaries G C L p r.1, r.2)

theorem measuredFilter_eq (G : V → V → Prop) (W C L U : Finset V) (p : ℕ) :
    measuredFilter G W C L U p =
    (activeFilter G W C L U p, activeVisits (residual G C) W L ∅ U p) := by
  unfold measuredFilter
  rw [measuredSides_eq]
  rfl

def measuredCandidate (G : V → V → Prop) (W C L T : Finset V) (d s : ℕ) :=
  if s = 0 then ({∅},0) else
    let H := residual G C
    let r := measuredSides H W (L \ C) T ∅ (d+s)
    ((filterGates H (L \ C) T r.1).biUnion (fun R => (R ∩ T).powersetCard s),r.2)

theorem measuredCandidate_eq (G : V → V → Prop) (W C L T : Finset V) (d s : ℕ) :
    measuredCandidate G W C L T d s =
    (fastCandidate G W C L T d s, if s = 0 then 0 else
      activeVisits (residual G C) W (L \ C) T ∅ (d+s)) := by
  simp only [measuredCandidate,measuredSides_eq,fastCandidate]
  split <;> rfl

/-- A comparison of charges can be carried through a walk even if its
iteration limit truncates the traversal. The fixed reserve d is retained. -/
theorem walk_compare {α : Type*} {scale d : ℕ}
    (f g : ℕ → α × ℕ → α × ℕ)
    (step : ∀ j x y, x.1 = y.1 → x.2 + d ≤ scale*y.2 →
      (f j x).1 = (g j y).1 ∧ (f j x).2 + d ≤ scale*(g j y).2)
    (H r i a m c : ℕ) (x y : α × ℕ) (he : x.1 = y.1) (hc : x.2 + d ≤ scale*y.2) :
    (walk H r i a f m c x).1 = (walk H r i a g m c y).1 ∧
    (walk H r i a f m c x).2 + d ≤ scale*(walk H r i a g m c y).2 := by
  induction m generalizing c x y with
  | zero => exact ⟨he,hc⟩
  | succ m ih =>
    simp only [walk]
    split
    · have hs := step (locate H r i c) x y he hc
      exact ih _ _ _ hs.1 hs.2
    · exact ⟨he,hc⟩

namespace Profile
variable (p : Profile h b) (G : V → V → Prop) (W : Finset V)

/-- Compare two costs on the same recursive traversal. They see identical
states, including on tickets which fail their final acceptance test. -/
theorem metered_compare (q : p.Ticket) {scale d : ℕ} {f g : Cost V}
    (le : ∀ i j L s, f i j L s ≤ scale*g i j L s)
    (i a : ℕ) (L : Finset V) (x y : St V × ℕ)
    (he : x.1 = y.1) (hc : x.2 + d ≤ scale*y.2) :
    (p.metered G W q f i a L x).1 = (p.metered G W q g i a L y).1 ∧
    (p.metered G W q f i a L x).2 + d ≤ scale*(p.metered G W q g i a L y).2 := by
  induction i generalizing a L x y with
  | zero =>
    simp only [metered,he,mul_add]
    exact ⟨trivial, by have := le 0 a L y.1; omega⟩
  | succ i ih =>
    have hz : x.2 + f (i+1) a L y.1 + d ≤ scale*(y.2 + g (i+1) a L y.1) := by
      rw [mul_add]
      have := le (i+1) a L y.1
      omega
    simp only [metered,he]
    split
    · split
      · refine walk_compare _ _ ?_ _ _ _ _ _ _ _ _ ?_ ?_
        · intro j x' y' he' hc'
          exact ih j _ x' y' he' hc'
        · rfl
        · exact hz
      · exact ⟨rfl,hz⟩
    · exact ⟨rfl,hz⟩

/-- Charge each visited cut tree by its network dimensions, path-search
counts and filter allowance. An initial interval without a trace search
still incurs one scan. -/
def visitTariff (mask : ℕ → Finset V) : Cost V
  | 0, j, L, x =>
      activeVisits (residual G x.1) W L ∅ x.2 (p.z j)
  | i+1, j, L, x =>
      let t := p.budgetAt i j + p.sizeAt i j
      if j = 1 then Fintype.card V + Compression.arcCount G else if p.sizeAt i j = 0 then 0 else
        activeVisits (residual G x.1) W (L \ x.1) (x.2 ∩ mask i) ∅ t

theorem visitTariff_le [Nonempty V] (mask : ℕ → Finset V)
    (i j : ℕ) (L : Finset V) (s : St V) :
    p.visitTariff G W mask i j L s ≤ 12 *
      p.tariff G W mask (Fintype.card V) (Compression.arcCount G) i j L s := by
  cases i with
  | zero => exact activeVisits_le ..
  | succ i =>
    simp only [visitTariff,tariff]
    split
    · exact Nat.le_mul_of_pos_left _ (by decide)
    · split
      · exact Nat.zero_le _
      · exact activeVisits_le ..

/-- Return an indexed trace family and its charge from one search. In the
first interval the only trace is already determined by the active mask. -/
def selectVisits (i a : ℕ) (A L : Finset V) (x : St V) : (ℕ → Finset V) × ℕ :=
  let T := x.2 ∩ A
  if a = 1 then
    (fun _ => T, Fintype.card V + Compression.arcCount G)
  else
    let r := measuredCandidate G W x.1 L T (p.budgetAt i a) (p.sizeAt i a)
    (pick r.1, r.2)

theorem selectVisits_eq (i a : ℕ) (mask : ℕ → Finset V) (L : Finset V) (x : St V) :
    p.selectVisits G W i a (mask i) L x =
      ((fun k => if a = 1 then x.2 ∩ mask i
        else pick (fastCandidate G W x.1 L (x.2 ∩ mask i) (p.budgetAt i a) (p.sizeAt i a)) k),
       p.visitTariff G W mask (i+1) a L x) := by
  by_cases ha : a = 1 <;> simp [selectVisits,visitTariff,measuredCandidate_eq,ha]

/-- Number of subsets offered to the nested mask choices, counted before
choosing a member, with the preceding mask fixed by the ticket. -/
def maskInputs (q : p.Ticket) :=
  ∑ i ∈ range (levels p.H - 1), ((p.masks W q.1 i).powersetCard (p.count (i+1))).card

/-- The last mask is carried forward so that extending the table does
not require a lookup. -/
structure MaskState (V : Type*) where
  data : Array (Finset V)
  last : Finset V
  inputs : ℕ

/-- Build the first k+1 masks, charging for the size of each subset
family just as it is used. The initial mask requires no subset choice. -/
def maskPrefix (q : p.Masks) : ℕ → MaskState V
  | 0 => ⟨#[W], W, 0⟩
  | i+1 =>
    let t := maskPrefix q i
    if hi : i ∈ range (levels p.H - 1) then
      let F := t.last.powersetCard (p.count (i+1))
      let A := pick F (q ⟨i,hi⟩).val
      ⟨t.data.push A, A, t.inputs + F.card⟩
    else t

omit [Fintype V] [DecidableEq V] in
theorem maskPrefix_spec (q : p.Masks) (k : ℕ) (hk : k ≤ levels p.H - 1) :
    (p.maskPrefix W q k).data.size = k+1 ∧
    (∀ i, i ≤ k → ((p.maskPrefix W q k).data[i]?).getD ∅ = p.masks W q i) ∧
    (p.maskPrefix W q k).last = p.masks W q k ∧
    (p.maskPrefix W q k).inputs =
      ∑ i ∈ range k, ((p.masks W q i).powersetCard (p.count (i+1))).card := by
  induction k with
  | zero => simp [maskPrefix,masks]
  | succ k ih =>
    obtain ⟨hlen,hidx,hlast,hcost⟩ := ih (by omega)
    have hkr : k ∈ range (levels p.H - 1) := mem_range.mpr hk
    simp only [maskPrefix,dif_pos hkr,hlast,Array.size_push,hlen,hcost,sum_range_succ]
    refine ⟨trivial,?_,by simp only [masks,dif_pos hkr],trivial⟩
    intro i hi
    rw [Array.getElem?_push,hlen]
    split
    · subst i
      simp only [masks,dif_pos hkr,Option.getD_some]
    · exact hidx i (by omega)

/-- Read the completed table by level, with the same empty defaults as
masks outside the range. The second component counts the subset inputs. -/
def maskTable (q : p.Ticket) : (ℕ → Finset V) × ℕ :=
  let t := p.maskPrefix W q.1 (levels p.H - 1)
  (fun i => (t.data[i]?).getD ∅, t.inputs)

omit [Fintype V] [DecidableEq V] in
theorem maskTable_eq (q : p.Ticket) :
    p.maskTable W q = (p.masks W q.1, p.maskInputs W q) := by
  obtain ⟨hlen,hidx,_,hcost⟩ := p.maskPrefix_spec W q.1 (levels p.H - 1) le_rfl
  refine Prod.ext ?_ hcost
  funext i
  by_cases hi : i ≤ levels p.H - 1
  · exact hidx i hi
  cases i with
  | zero => omega
  | succ i =>
    have hout : i ∉ range (levels p.H - 1) := by rw [mem_range]; omega
    have hsize : (p.maskPrefix W q.1 (levels p.H - 1)).data.size ≤ i+1 := by omega
    simp only [maskTable,Array.getElem?_eq_none hsize,masks,dif_neg hout,Option.getD_none]

/-- At each level read the mask and prepare the child runner before binding
the interval arguments. All intervals at this level share these values.
Each separator or trace search supplies both the available choices and
their cost. Out-of-range indices leave the state fixed but incur a charge. -/
def runVisitsWith (q : p.Ticket) (mask : ℕ → Finset V) :
    ℕ → (ℕ → Finset V → St V × ℕ → St V × ℕ)
  | 0 => fun j L y =>
    let r := measuredFilter G W y.1.1 L y.1.2 (p.z j)
    let x := if hj : j ∈ Icc 1 p.H then
        let Z := pick r.1 (q.2.1 ⟨j,hj⟩).val
        (y.1.1 ∪ Z, y.1.2 \ L)
      else y.1
    (x, y.2 + r.2)
  | i+1 =>
    let A := mask i
    let child := runVisitsWith q mask i
    fun a L y =>
      let r := p.selectVisits G W i a A L y.1
      let z := (y.1,y.2 + r.2)
      if hi : i ∈ range (levels p.H) then
        if ha : a ∈ starts p.H p.r (i+1) then
          let choice := q.2.2 ⟨i,hi⟩ ⟨a,ha⟩
          let parts := part (r.1 choice.1.val) a choice.2
          let c := stop p.H p.r (i+1) a
          walk p.H p.r i a (fun j => child j (parts j)) (c+1-a) c z
        else z
      else z

theorem runVisitsWith_eq (q : p.Ticket) (i : ℕ) :
    p.runVisitsWith G W q (p.masks W q.1) i =
      p.metered G W q (p.visitTariff G W (p.masks W q.1)) i := by
  induction i with
  | zero =>
    funext j L y
    simp only [runVisitsWith,metered,measuredFilter_eq,leaf,visitTariff]
  | succ i ih =>
    funext a L y
    simp only [runVisitsWith,metered,ih,selectVisits_eq,select]

/-- The traversal and its initial charge use a single mask table. -/
def prepareVisits (q : p.Ticket) :=
  let t := p.maskTable W q
  (p.runVisitsWith G W q t.1,
    (t.2 + 3 * steps p.H p.r + 1) * (Fintype.card V + Compression.arcCount G))

def runVisits (q : p.Ticket) := (p.prepareVisits G W q).1

theorem runVisits_eq (q : p.Ticket) (i a : ℕ) (L : Finset V) (y : St V × ℕ) :
    p.runVisits G W q i a L y =
      p.metered G W q (p.visitTariff G W (p.masks W q.1)) i a L y := by
  simp only [runVisits,prepareVisits,maskTable_eq,runVisitsWith_eq]

omit [Fintype V] [DecidableEq V] in
theorem masks_subset (q : p.Masks) (i : ℕ) : p.masks W q i ⊆ W := by
  induction i with
  | zero => exact Subset.refl _
  | succ i ih =>
    rw [masks]
    split
    · unfold pick
      split
      · rename_i hi hj
        let F := (p.masks W q i).powersetCard (p.count (i+1))
        let Z := (orderOf F).symm ⟨_,hj⟩
        exact (mem_powersetCard.mp Z.property).1.trans ih
      · exact empty_subset _
    · exact empty_subset _

omit [Fintype V] [DecidableEq V] in
theorem maskInputs_le (q : p.Ticket) (hw : W.card ≤ h) :
    p.maskInputs W q ≤ 2^(2*h) := by
  have hs : levels p.H - 1 ≤ 2^h :=
    (Nat.sub_le _ _).trans ((levels_le_logStar p.H).trans
      ((logStar_le_self p.H).trans (p.ht.trans Nat.lt_two_pow_self.le)))
  have hu : ∀ i, ((p.masks W q.1 i).powersetCard (p.count (i+1))).card ≤ 2^h := by
    intro i
    rw [card_powersetCard]
    exact (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) ((card_le_card (p.masks_subset W q.1 i)).trans hw))
  unfold maskInputs
  apply le_trans (sum_le_card_nsmul _ _ (2^h) (fun i _ => hu i))
  rw [card_range,nsmul_eq_mul,Nat.cast_id,two_mul,pow_add]
  exact Nat.mul_le_mul_right _ hs

/-- Fixed scan charges outside the cut-tree calls. We count one input scan
per candidate nested mask, three scans per interval (and the final check)
for locating, indexing and partitioning, and one for the final set tests.
These are scan allowances, independent of the representation of indices. -/
def setupVisits (q : p.Ticket) :=
  (p.maskInputs W q + 3 * steps p.H p.r + 1) * (Fintype.card V + Compression.arcCount G)

theorem prepareVisits_eq (q : p.Ticket) :
    p.prepareVisits G W q = (p.runVisits G W q, p.setupVisits G W q) := by
  refine Prod.ext rfl ?_
  simp only [prepareVisits,maskTable_eq,setupVisits]

omit [DecidableEq V] in
theorem setupVisits_le (q : p.Ticket) (hw : W.card ≤ h) :
    p.setupVisits G W q + 3 * (Fintype.card V + Compression.arcCount G) ≤
      allowance h b (Fintype.card V) (Compression.arcCount G) := by
  unfold setupVisits allowance
  rw [← add_mul]
  apply Nat.mul_le_mul_right
  have hm := p.maskInputs_le W q hw
  have hs := steps_exp_le p.ht p.r
  have hp : 0 < (2:ℕ)^(2*h) := Nat.pow_pos (by decide)
  calc
    _ ≤ 8 * 2^(2*h) := by omega
    _ = 2^(3+2*h) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

omit [DecidableEq V] in
theorem setup_cycle_le (q : p.Ticket) (hw : W.card ≤ h) (X : Finset V) :
    p.setupVisits G W q + Cycle.visits G X ≤
      allowance h b (Fintype.card V) (Compression.arcCount G) :=
  (Nat.add_le_add_left (Cycle.visits_le G X) _).trans (p.setupVisits_le G W q hw)

/-- The counter used for a disjoint call. Count the
complete SCC and arc checks on the returned deletion set, even if another
acceptance condition could have rejected the ticket earlier. -/
def executeVisits (q : p.Ticket) : St V × ℕ :=
  let t := p.prepareVisits G W q
  let r := t.1 (levels p.H) 1 W ((∅,W),t.2)
  (r.1,r.2 + Cycle.visits G r.1.1)

/-- The scan allowance pays for both setup and the final cycle test. Only
the cut traversal and its filters need the comparison factor of twelve. -/
theorem executeVisits_spec [Nonempty V] (q : p.Ticket) (hw : W.card ≤ h) :
    (p.executeVisits G W q).1 =
      (p.execute G W (Fintype.card V) (Compression.arcCount G) q).1 ∧
    (p.executeVisits G W q).2 ≤
      12 * (p.execute G W (Fintype.card V) (Compression.arcCount G) q).2 := by
  let n := Fintype.card V
  let m := Compression.arcCount G
  let X := (p.execute G W n m q).1.1
  have h0 : p.setupVisits G W q + Cycle.visits G X ≤ 12 * allowance h b n m :=
    (p.setup_cycle_le G W q hw X).trans (Nat.le_mul_of_pos_left _ (by decide))
  have ht := p.metered_compare G W q (d := Cycle.visits G X) (p.visitTariff_le G W (p.masks W q.1))
    (levels p.H) 1 W ((∅,W), p.setupVisits G W q) ((∅,W), allowance h b n m) rfl h0
  simp only [executeVisits,prepareVisits_eq,runVisits_eq]
  rw [ht.1]
  exact ⟨rfl,ht.2⟩

end Profile

def totalVisits (G : V → V → Prop) (W : Finset V) (b : ℕ) :=
  ∑ q : Branch W.card b, (q.1.executeVisits G W q.2).2

theorem totalVisits_le (G : V → V → Prop) (W : Finset V) (b : ℕ) (hw : W.Nonempty) :
    totalVisits G W b ≤ 12 * totalWork G W b (Fintype.card V) (Compression.arcCount G) := by
  let _ : Nonempty V := ⟨hw.choose⟩
  unfold totalVisits totalWork
  rw [mul_sum]
  exact sum_le_sum fun q _ => (q.1.executeVisits_spec G W q.2 le_rfl).2

/-- A factor twelve for the visit comparison and another factor two
for the reserve in compression both fit inside the original bound. -/
theorem scaled_totalWork_le (G : V → V → Prop) (W : Finset V) (b n m : ℕ)
    (hw : W.Nonempty) (a : ℕ) (ha : 1 ≤ a) :
    24 * totalWork G W b n m ≤ disjointTime a 34 W.card b n m := by
  have hc : Fintype.card (Branch W.card b) ≤ 2^(a*b*logStar W.card + 24*(W.card+b)) := by
    apply (branches_sharp _ _).trans
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ ha)) _)
  have hs : totalWork G W b n m ≤ Fintype.card (Branch W.card b) *
      (2^(2*W.card) * Profile.allowance W.card b n m) := by
    unfold totalWork
    apply (sum_le_card_nsmul _ _ _ (fun q _ =>
      (q.1.execute_spec G W n m q.2 (card_pos.mpr hw)).2)).trans
    rw [card_univ,nsmul_eq_mul,Nat.cast_id]
  apply (Nat.mul_le_mul (show 24 ≤ 2^5 by decide) (hs.trans (Nat.mul_le_mul_right _ hc))).trans
  unfold Profile.allowance disjointTime
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← pow_add,← pow_add,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem totalVisits_bound (G : V → V → Prop) (W : Finset V) (b : ℕ) (hw : W.Nonempty)
    (a : ℕ) (ha : 1 ≤ a) :
    2 * totalVisits G W b ≤ disjointTime a 34 W.card b (Fintype.card V) (Compression.arcCount G) := by
  have h := Nat.mul_le_mul_left 2 (totalVisits_le G W b hw)
  rw [← mul_assoc] at h
  exact h.trans (scaled_totalWork_le G W b _ _ hw a ha)

end
end DFVS
