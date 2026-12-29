import GateVisit

/-! # The terminal bank as a binary counter -/
namespace DFVS.Flat.GateMachine
open Cslib.WordRAM
open Induce (Mem)
open Indexed (Mask Code zero single cup)
open Slots (BankAt Words GraphAt width WritesIn Keep)
open Indexed.Data (order)

variable {V : Type} [DecidableEq V] [Fintype V] {key : V → ℕ} {d : Indexed.Data V}
  {a : Config} {w j : ℕ} {b : Bank} {W S T X : Mask V} {r : ℕ × Mask V} {v : V}

private theorem raised_card (hd : d.Valid) (h : X v = false) :
    (d.card (cup (single v) X)).val = (d.card X).val+1 := by
  rw [hd.card,hd.card,Indexed.read_cup,Indexed.read_single,← Finset.insert_eq]
  exact Finset.card_insert_of_notMem (by simp [h])

omit [Fintype V] [DecidableEq V] in
private theorem flip_mem (g : Ready a w key d)
    (h : Holds a w key d X r b) (v : V) (j k c : ℕ) (hk : k = 0 ∨ k = 1) :
    let z := flip b j (key v+6*a.q) k c
    Words (width a.q) z.mem ∧ WritesIn b.mem z.mem (6*a.q) (7*a.q) := by
  have hv := g.hn.lt v
  have hw := Slots.room (i := 0) (show 0 < a.q by omega) (by omega)
  refine ⟨?_,fun i l => Function.update_of_ne (by omega) _ _⟩
  intro i
  change Fits (width a.q) (Function.update b.mem (key v+6*a.q) k i)
  by_cases eq : i = key v+6*a.q
  · rw [eq,Function.update_self]
    exact hw.of_le (by unfold Slots.stride; omega)
  rw [Function.update_of_ne eq]
  exact h.words _

private theorem turn_on (g : Ready a w key d) (h : Holds a w key d X r b)
    (lo : 12*a.q ≤ j) (hi : j < a.e) (hit : b.mem j = key v) (hc : b.i = j+1)
    (hx : X v = false) :
    ∃ u, Run w a 28 b 0 u 9 ∧ Holds a w key d (cup (single v) X) r u ∧ Retains a b u := by
  have hv := g.hn.lt v
  have off : b.mem (key v+6*a.q) = 0 := by rw [h.subset,hx]; rfl
  have inc : b.c+1 = (d.card (cup (single v) X)).val := by rw [raised_card g.hd hx,h.card]
  have fit := g.fits
  have bound := g.cursor.2
  have fc : Fits w (b.c+1) := by
    rw [inc,Indexed.Data.val_card]
    have := List.length_filter_le (cup (single v) X) d.vs
    have limit := g.hv
    unfold Indexed.Data.vol at limit
    exact fit.of_le (by omega)
  obtain ⟨words,fr⟩ := flip_mem g h v j 1 (b.c+1) (.inr rfl)
  refine ⟨_,raise lo (fit.of_le (by omega)) hit hv hc off fc,
    ⟨words,Block.HoldsList.frame h.graph (fun _ l _ => fr _ (.inr (by omega))),?_,inc,
      h.rank,h.answer.frame g.hn.lt (fr.keep (.inr le_rfl)),h.fit⟩,fr.keep (.inr (by omega))⟩
  intro u
  change Function.update b.mem _ 1 _ = _
  by_cases eq : u = v
  · subst u; simp [single,cup]
  rw [Function.update_of_ne (fun e => eq (g.hn.inj (Nat.add_right_cancel e))),h.subset]
  simp [cup,single,eq]

private theorem turn_off (g : Ready a w key d) (h : Holds a w key d (cup (single v) X) r b)
    (lo : 12*a.q ≤ j) (hi : j < a.e) (hit : b.mem j = key v) (hc : b.i = j+1)
    (hx : X v = false) :
    ∃ u, Run w a 28 b 28 u 9 ∧ Holds a w key d X r u ∧ Retains a b u ∧ u.i = j := by
  have hv := g.hn.lt v
  have on : b.mem (key v+6*a.q) = 1 := by rw [h.subset]; simp [cup,single]
  have dec : b.c-1 = (d.card X).val := by rw [h.card,raised_card g.hd hx,Nat.add_sub_cancel]
  have fit := g.fits
  have bound := g.cursor.2
  have fc : Fits w (b.c-1) := by
    rw [dec,Indexed.Data.val_card]
    have := List.length_filter_le X d.vs
    have limit := g.hv
    unfold Indexed.Data.vol at limit
    exact fit.of_le (by omega)
  obtain ⟨words,fr⟩ := flip_mem g h v j 0 (b.c-1) (.inl rfl)
  refine ⟨_,lower lo (fit.of_le (by omega)) hit hv hc on fc,
    ⟨words,Block.HoldsList.frame h.graph (fun _ l _ => fr _ (.inr (by omega))),?_,dec,
      h.rank,h.answer.frame g.hn.lt (fr.keep (.inr le_rfl)),h.fit⟩,fr.keep (.inr (by omega)),rfl⟩
  intro u
  change Function.update b.mem _ 0 _ = _
  by_cases eq : u = v
  · subst u; simp [hx]
  rw [Function.update_of_ne (fun e => eq (g.hn.inj (Nat.add_right_cancel e))),h.subset]
  simp [cup,single,eq]

variable {L : List V}

omit [Fintype V] [DecidableEq V] in
private theorem list_kept (g : Ready a w key d)
    (lo : 12*a.q ≤ j) (hi : j+L.length = a.e)
    (keys : Block.HoldsList j (L.map key) b.mem) {z : Bank} (fr : Retains a b z) :
    Block.HoldsList j (L.map key) z.mem := by
  have := g.cursor.2
  have := Pivot.low (lt_of_lt_of_le (Nat.succ_pos _) g.hv : 0 < a.q)
  apply keys.frame
  intro i l h
  rw [List.length_map] at h
  exact fr i (by omega) (by omega)

/-- Start a suffix at PC 0 with its bits off. At exit the suffix
has returned to zero and the cursor points just before its start. -/
theorem loop (g : Ready a w key d) (h : Holds a w key d X r b)
    (lo : 12*a.q ≤ j) (hi : j+L.length = a.e)
    (keys : Block.HoldsList j (L.map key) b.mem)
    (nd : L.Nodup) (hz : ∀ v ∈ L, X v = false) (W S T : Mask V) :
    let f := d.enumSub (GateFilter.choose d W S T a.p a.s) L X r
    ∃ z t, Trace w a key d W S T 0 b 28 z t ∧ Holds a w key d X f.val z ∧
      Retains a b z ∧ z.i = j ∧ t+18 ≤ 30*f.time := by
  induction L generalizing X r b j with
  | nil =>
    have eq : j = a.e := hi
    subst j
    exact visit g h W S T
  | cons v L ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨head,tail⟩ := Block.holdsList_cons_iff.mp keys
    obtain ⟨off,zeros⟩ := List.forall_mem_cons.mp hz
    rw [List.length_cons] at hi
    have len : j+1+L.length = a.e := by omega
    have lo' : 12*a.q ≤ j+1 := by omega
    obtain ⟨U,t₁,first,r₁,f₁,c₁,l₁⟩ := ih h lo' len tail nd zeros
    have pj : U.mem j = key v :=
      (Block.holdsList_cons_iff.mp (list_kept (L := v::L) g lo hi keys f₁)).1
    obtain ⟨Y,up,on,f₂⟩ := turn_on g r₁ lo (by omega) pj c₁ off
    have kept := list_kept g lo' len tail (f₁.trans f₂)
    have rest : ∀ u ∈ L, cup (single v) X u = false := by
      intro u hu
      have ne : u ≠ v := by rintro rfl; contradiction
      simp [single,cup,ne,zeros u hu]
    obtain ⟨Z,t₂,last,r₂,f₃,c₂,l₂⟩ := ih on lo' len kept nd rest
    have frame := (f₁.trans f₂).trans f₃
    have qj : Z.mem j = key v :=
      (Block.holdsList_cons_iff.mp (list_kept (L := v::L) g lo hi keys frame)).1
    obtain ⟨N,down,hold,f₄,c₄⟩ := turn_off g r₂ lo (by omega) qj c₂ off
    simp only [Indexed.Data.enumSub,Code.val_bind,Code.time_bind,g.hd.materialize]
    exact ⟨_,_,((first.seq (.run up f₂)).seq last).seq (.run down f₄),hold,
      frame.trans f₄,c₄,by omega⟩

end DFVS.Flat.GateMachine
