import DFVS.RamMachine

/-!
# Validation under arbitrary vertex numbering

Only the verifier receives numbered vertices. We keep the original ticket
order, including any dependence of that order on the type of the vertices.
-/
namespace DFVS.RamLabel
open Finset Compression RamCheck RamCycle RamStream

variable {V : Type} {n : ℕ} (e : V ≃ Fin n) (G : V → V → Prop)

def graph (u v : Fin n) := G (e.symm u) (e.symm v)

def label (s : Profile.St V) : Profile.St (Fin n) :=
  (s.1.map e.toEmbedding,s.2.map e.toEmbedding)

theorem unlabel (X : Finset V) :
    (X.map e.toEmbedding).map e.symm.toEmbedding = X := by
  ext x
  simp only [mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply]

private theorem carry {A B : Type} (f : A → B) {R : A → A → Prop} {S : B → B → Prop}
    {X : Finset A} {Y : Finset B} (hr : ∀ x y, R x y → S (f x) (f y))
    (hy : ∀ x, x ∉ X → f x ∉ Y) {x y : A} (h : Pos R X x y) :
    Pos S Y (f x) (f y) := by
  induction h with
  | single h => exact .single ⟨hy _ h.1,hr _ _ h.2.1,hy _ h.2.2⟩
  | tail _ h ih => exact ih.tail ⟨hy _ h.1,hr _ _ h.2.1,hy _ h.2.2⟩

theorem fvs (X : Finset V) :
    FVS (graph e G) (X.map e.toEmbedding) ↔ FVS G X := by
  constructor
  · intro h x hx
    apply h (e x)
    exact carry e (fun _ _ h => by simpa [graph] using h)
      (fun _ h => by simpa [mem_map_equiv] using h) hx
  · intro h x hx
    apply h (e.symm x)
    exact carry e.symm (fun _ _ h => h) (fun _ h => by simpa [mem_map_equiv] using h) hx

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem arcs : arcCount (graph e G) = arcCount G := by
  classical
  unfold arcCount
  apply card_bij' (fun p _ => (e.symm p.1,e.symm p.2)) (fun p _ => (e p.1,e p.2))
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa only [graph,Equiv.symm_apply_apply] using (mem_filter.mp hp).2
  · intro p _
    simp
  · intro p _
    simp

omit [Fintype V] [DecidableEq V] in
theorem relabel_accept (W : Finset V) (b : ℕ) (s : Profile.St V) :
    accept (graph e G) (W.map e.toEmbedding) b (label e s) ↔ accept G W b s := by
  simp only [accept,label,map_eq_empty,card_map,disjoint_map,fvs]

/-- The input stream is numbered when emitted and the returned bit mask
is interpreted in the caller's numbering. This is a semantic interface,
not an implementation of the emitting code. -/
def verify (g : Input n) (W : Finset V) (b : ℕ) (xs : List (Profile.St V)) :
    Run V :=
  let r := machine g b (bits (W.map e.toEmbedding)) ((xs.map (label e)).map encode) (blank n)
  ⟨(r.1.map members).map (Finset.map e.symm.toEmbedding), r.2⟩

theorem verify_spec (g : Input n) (hg : g.graph = graph e G) (W : Finset V)
    (b : ℕ) (xs : List (Profile.St V)) :
    let r := verify e g W b xs
    r.out = (xs.find? fun s => decide (accept G W b s)).map Prod.fst ∧
    r.work ≤ 1 + xs.length * (10*n + g.arcs + 6) := by
  obtain ⟨he,hc⟩ := consume_spec g g.arcs b rfl (W.map e.toEmbedding) (xs.map (label e))
  rw [hg,List.find?_map] at he
  rw [List.length_map] at hc
  refine ⟨?_,by simpa only [verify,machine_eq] using hc⟩
  have htest : ((fun s => decide (accept (graph e G) (W.map e.toEmbedding) b s)) ∘ label e) =
      fun s => decide (accept G W b s) := by
    funext s
    simp only [Function.comp_apply,relabel_accept]
  simp only [verify,machine_eq,he,htest,Option.map_map,Function.comp_def,label,unlabel]

noncomputable def records (W : Finset V) (b : ℕ) :=
  (univ : Finset (Branch W.card b)).toList.map
    (fun q => q.1.executeVisits G W q.2)

/-- The ticket type depends only on the two sizes. Construct one ticket
using an edgeless graph, regardless of the graph actually being solved. -/
theorem records_pos (W : Finset V) (hw : W.Nonempty) (b : ℕ) :
    0 < (records G W b).length := by
  have hem (A : Finset V) : FVS (fun _ _ => False) A := by
    intro v p
    cases p with
    | single h => exact h.2.1
    | tail _ h => exact h.2.1
  obtain ⟨s⟩ := sweep_exists (hem W) (hem ∅) (by simp)
    (show (∅ : Finset V).card ≤ b by simp)
  obtain ⟨q,_⟩ := s.run_correct hw
  simp only [records,List.length_map,length_toList,card_univ]
  exact Fintype.card_pos_iff.mpr ⟨⟨s.profile,q⟩⟩

theorem volume (W : Finset V) (b : ℕ) :
    (records G W b).length * (Fintype.card V + arcCount G) ≤
      ((records G W b).map Prod.snd).sum := by
  let L := records G W b
  have h (r : Profile.St V × ℕ) (hr : r ∈ L) :
      Fintype.card V + arcCount G ≤ r.2 := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
    unfold Profile.executeVisits Cycle.visits
    dsimp only
    omega
  simpa using List.sum_le_sum h

/-- Remove the old cycle charge before adding the charge for the consumer. -/
noncomputable def indexed (g : Input n) (W : Finset V) (b : ℕ) : Run V :=
  let L := records G W b
  let r := verify e g W b (L.map Prod.fst)
  let prep := (L.map (fun x => x.2 - Cycle.visits G x.1.1)).sum
  ⟨r.out,prep + r.work⟩

theorem indexed_spec (g : Input n) (hg : g.graph = graph e G) (hs : g.Simple)
    (W : Finset V) (hw : W.Nonempty) (b : ℕ) :
    (indexed e G g W b).out = (measuredCall G W b).out ∧
    (indexed e G g W b).work ≤ 18 * (measuredCall G W b).work := by
  let L := records G W b
  obtain ⟨he,hc⟩ := verify_spec e G g hg W b (L.map Prod.fst)
  refine ⟨he,?_⟩
  have hn : Fintype.card V = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
  have ha := (g.arcs_eq hs).trans ((congrArg arcCount hg).trans (arcs e G))
  have ht := volume G W b
  change L.length * _ ≤ _ at ht
  rw [hn,← ha] at ht
  rw [List.length_map] at hc
  have hl : 0 < L.length := records_pos G W hw b
  have hp : 0 < n := by
    obtain ⟨v,_⟩ := hw
    exact (Nat.zero_le _).trans_lt (e v).isLt
  have hcost : L.length * (10*n+g.arcs+6) ≤ 16 * (L.map Prod.snd).sum := by
    refine le_trans (Nat.mul_le_mul_left L.length
      (show 10*n+g.arcs+6 ≤ 16*(n+g.arcs) by omega)) ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ ht
  have hpos : 0 < (L.map Prod.snd).sum := lt_of_lt_of_le (Nat.mul_pos hl (by omega)) ht
  have hd : (L.map (fun x => x.2 - Cycle.visits G x.1.1)).sum ≤ (L.map Prod.snd).sum :=
    List.sum_le_sum (fun _ _ => Nat.sub_le _ _)
  change (L.map (fun x => x.2 - Cycle.visits G x.1.1)).sum +
    (verify e g W b (L.map Prod.fst)).work ≤ 18 * (L.map Prod.snd).sum
  omega

end DFVS.RamLabel
