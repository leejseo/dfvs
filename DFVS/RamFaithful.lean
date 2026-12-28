import DFVS.RamWalk

/-! # Existence of a successful ticket in the input ordering -/
namespace DFVS.Indexed
open RamTicket Finset Sweep
variable {V : Type} [DecidableEq V] [Fintype V] {d : Data V} {W : Mask V}
variable {h b : ℕ} {p : Profile h b}

namespace Data
variable (t : Meta p)

theorem Valid.divideAt_val (hd : d.Valid) (W : Mask V) (i a : ℕ)
    (A L : Mask V) (x : State V) (q : p.Split i a) :
    (d.divideAt t W i a A L x q).val =
    (d.color (if a = 1 then capM x.2 A else
      (d.traceChoice W x.1 L (capM x.2 A) h b (p.budgetAt i a) (p.sizeAt i a) q.1.val).val)
      a (p.sizeAt i a) q.2).val := by
  simp only [divideAt,Code.val_bind,hd.materialize,t.budget_val]
  have eq := (val_attach (t.width i a)).trans (t.width_val i a)
  generalize (attach (t.width i a)).val = s at eq ⊢
  obtain ⟨k,hk⟩ := s
  change k = _ at eq
  subst eq
  split <;> rfl

theorem traverse_succ (d : Data V) (W : Mask V) (q : p.Ticket) (i a : ℕ)
    (hi : i < levels p.H) (ha : a ∈ starts p.H p.r (i+1)) (L : Mask V) (x : State V) :
    (d.traverse t W q (i+1) a L x).val =
      let A := (d.nested t W q.1 i).val
      let P := (d.divideAt t W i a A L x (q.2.2 ⟨i,mem_range.mpr hi⟩ ⟨a,ha⟩)).val
      let c := stop p.H p.r (i+1) a
      walk p.H p.r i a (fun j y => (d.traverse t W q i j (P j) y).val) (c+1-a) c x := by
  have he : i < t.L := t.levels_eq.symm ▸ hi
  have hy : (attach (t.start (i+1) a)).val.val = true := by simp [ha]
  simp only [traverse,dif_pos he,Code.val_bind,dif_pos hy,t.last_val,children_val]

end Data

namespace Realize
variable (hd : d.Valid) (s : Sweep d.rel (read W) b) (t : Meta s.profile)

def atLayer (j : ℕ) : State V := (bits (s.C j),bits (active (read W) s.ρ j))

include hd in
theorem nested_exists : ∃ q : s.profile.Masks, ∀ i, i < levels s.H →
    (d.nested t W q i).val = bits (s.sparse s.profile.r i) := by
  let p := s.profile
  have aux (i : ↥(range (levels p.H - 1))) :
      ∃ k : Fin ((p.count i).choose (p.count (i.val+1))),
        (d.thin (bits (s.sparse p.r i)) (read W).card (p.count (i.val+1)) k.val).val =
          bits (s.sparse p.r (i.val+1)) := by
    have es : (read (bits (s.sparse p.r i))).card = p.count i := by
      rw [read_bits,s.sparse_card]; rfl
    have hs : (read (bits (s.sparse p.r i))).card ≤ (read W).card := by
      rw [read_bits]; exact card_le_card (filter_subset _ _)
    have hb : s.sparse p.r (i.val+1) ⊆ read (bits (s.sparse p.r i)) := by
      rw [read_bits]; exact s.sparse_anti p.r (Nat.le_succ _)
    obtain ⟨j,hj⟩ := hd.thin_exists hs hb (show _ = p.count (i.val+1) from s.sparse_card _ _)
    refine ⟨Fin.cast (congrArg (fun n => n.choose (p.count (i.val+1))) es) j,?_⟩
    exact Data.read_inj (hj.trans (read_bits _).symm)
  choose q hq using aux
  refine ⟨q,?_⟩
  intro i hi
  induction i with
  | zero => simp [Data.nested,s.sparse_zero]
  | succ i ih =>
    have hi' : i < t.L-1 := by rw [t.levels_eq]; change i < levels s.H-1; omega
    simp only [Data.nested,dif_pos hi',Code.val_bind,t.cnt_val,ih (by omega)]
    exact hq ⟨i,mem_range.mpr (by rw [← t.levels_eq]; exact hi')⟩

include hd in
theorem oneCut (j : ↥(Icc 1 s.H)) :
      ∃ k : Fin (4^s.deletedSize j), read (d.chooseCut W (bits (s.C j))
        (bits (layer (read W) s.ρ j)) (bits (active (read W) s.ρ j))
        (s.deletedSize j) k.val).val = s.C (j.val-1) \ s.C j := by
    refine hd.chooseCut_exists W (bits (s.C j)) (bits (layer (read W) s.ρ j))
      (bits (active (read W) s.ρ j)) (s.deletedSize j) (Z := s.C (j.val-1) \ s.C j) ?_ ?_ ?_ ?_
    · rw [read_bits]; exact filter_subset _ _
    · rw [read_bits]; exact filter_subset _ _
    · simp only [read_bits]; exact s.step j (mem_Icc.mp j.2).1 (mem_Icc.mp j.2).2
    · exact (if_pos j.2).symm.le

include hd in
theorem bottom_exists : ∃ q : s.profile.Cuts, ∀ j ∈ Icc 1 s.H,
    (d.bottom t W q j (bits (layer (read W) s.ρ j)) (atLayer s j)).val = atLayer s (j-1) := by
  have aux := oneCut hd s
  let q : s.profile.Cuts := fun j => (aux j).choose
  have hq (j : ↥(Icc 1 s.H)) := (aux j).choose_spec
  refine ⟨q,?_⟩
  intro j hj
  have hj' : 1 ≤ j ∧ j ≤ s.profile.H := mem_Icc.mp hj
  have e : active (read W) s.ρ j \ layer (read W) s.ρ j = active (read W) s.ρ (j-1) := by
    ext v
    simp only [mem_sdiff,mem_active,mem_layer]
    by_cases hv : v ∈ read W <;> simp [hv]
    omega
  simp only [Data.bottom,dif_pos hj',Code.val_bind,t.del_val,hd.materialize,Code.val_pure,atLayer]
  apply Prod.ext <;> apply Data.read_inj
  · simp only [read_cup,read_bits]
    exact (congrArg (s.C j ∪ ·) (hq ⟨j,hj⟩)).trans (s.deleted le_rfl)
  · simp only [read_diff,read_bits,e]


def Covers (i a : ℕ) (q : s.profile.Split i a) : Prop :=
  ∀ L, (a ≠ 1 → read L = layer (read W) s.ρ a) →
    ∀ j ∈ starts s.H s.profile.r i, j ∈ Icc a (stop s.H s.profile.r (i+1) a) →
      Needed i j →
        read ((d.divideAt t W i a (bits (s.sparse s.profile.r i)) L
          (atLayer s (stop s.H s.profile.r (i+1) a)) q).val j) = layer (read W) s.ρ j

include hd in
theorem split_exists {i a : ℕ} (ha : a ∈ starts s.H s.profile.r (i+1)) :
    ∃ q, Covers s t i a q := by
  let r := s.profile.r
  let c := stop s.H r (i+1) a
  let A := s.sparse r i
  let U := active (read W) s.ρ c
  let B := block (read W) s.ρ a c ∩ A
  let Z := s.C (a-1) \ s.C c
  let T := capM (bits U) (bits A)
  let D := s.profile.budgetAt i a
  let w := s.profile.sizeAt i a
  have h1 := (mem_starts.mp ha).1
  have hac : a ≤ c := (stop_bounds ha).1
  have hc : c ≤ s.H := (stop_bounds ha).2
  have hw : B.card = w := s.sparse_count r i a c
  have hz : Z.card = D := (s.deletion_sum h1 hac hc).symm
  have ht : read T = U ∩ A := by simp [T]
  have htu : read T ⊆ read W := by rw [ht]; exact inter_subset_left.trans (filter_subset _ _)
  have hidx : ∃ k : Fin (s.profile.optionsAt i a), ∀ L,
      (a ≠ 1 → read L = layer (read W) s.ρ a) →
      (if a = 1 then T else
        (d.traceChoice W (bits (s.C c)) L T (read W).card b D w k.val).val) = bits B := by
    by_cases ha' : a = 1
    · refine ⟨⟨0,by simp [Profile.optionsAt,ha']⟩,fun _ _ => ?_⟩
      rw [if_pos ha']
      have eb : block (read W) s.ρ a c = U := by
        ext v
        rw [mem_block,mem_active,ha']
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,s.positive v h.1,h.2⟩⟩
      apply Data.read_inj
      rw [ht,read_bits]
      exact congrArg (· ∩ A) eb.symm
    have he : Reach d.rel (s.C c ∪ Z) (layer (read W) s.ρ a) ∩ read T = B := by
      rw [ht,← inter_assoc]
      exact s.recover h1 hac hc A
    have hdw : Disjoint Z (read W) :=
      s.disjoint.mono_left (sdiff_subset.trans (s.anti (Nat.zero_le _)))
    have hs : 0 < w := levelS_pos ha ha' s.profile.pos
    have hm := mem_candidate (filter_subset (fun v => s.ρ v = a) (read W))
      htu hdw hz.le ((congrArg card he).trans hw)
    have hp : D+w ≤ (read W).card+b := (Nat.add_le_add
      (budget_bound s.profile i ⟨a,ha⟩) (size_bound s.profile i ⟨a,ha⟩)).trans_eq (add_comm _ _)
    obtain ⟨k,hk⟩ := hd.trace_exists W (bits (s.C c)) (bits (layer (read W) s.ρ a)) T
      (card_le_card htu) hp hs.ne' (B := B) (by simp only [read_bits]; rw [← he]; exact hm)
    have ho : cap D w = s.profile.optionsAt i a := by rw [Profile.optionsAt,if_neg ha']
    refine ⟨Fin.cast ho k,fun L hL => ?_⟩
    rw [if_neg ha',show L = bits (layer (read W) s.ρ a) by rw [← hL ha',bits_read]]
    exact Data.read_inj (hk.trans (read_bits _).symm)
  obtain ⟨k,hk⟩ := hidx
  have len : c + 1 - a ≤ period (i+1) := stop_length ha
  obtain ⟨f,hf⟩ := hd.color_exists (S := bits B) (a := a) (m := period (i+1)) s.ρ
    ((congrArg card (read_bits B)).trans hw) (by
      intro v hv
      rw [read_bits] at hv
      obtain ⟨_,hl,hu⟩ := mem_block.mp (mem_inter.mp hv).1
      omega)
  refine ⟨(k,f),?_⟩
  intro L hL j hj hjc need
  rw [hd.divideAt_val]
  change read ((d.color _ a w f).val j) = _
  erw [hk L hL,hf,read_bits]
  have hr : j % period i = r % period i := by
    rcases need with h|h
    · simp [h, Nat.mod_one]
    exact ((mem_starts.mp hj).2.2.resolve_left h).2
  ext v
  rw [mem_filter,mem_layer]
  refine ⟨fun h => ⟨(mem_block.mp (mem_inter.mp h.1).1).1,h.2⟩,?_⟩
  rintro ⟨hv,hj'⟩
  exact ⟨mem_inter.mpr ⟨mem_block.mpr ⟨hv,by rw [hj']; exact mem_Icc.mp hjc⟩,
    mem_filter.mpr ⟨hv,by rw [hj']; exact hr⟩⟩,hj'⟩


structure Faithful (q : s.profile.Ticket) : Prop where
  masks : ∀ i, i < levels s.H → (d.nested t W q.1 i).val = bits (s.sparse s.profile.r i)
  cuts : ∀ j ∈ Icc 1 s.H,
    (d.bottom t W q.2.1 j (bits (layer (read W) s.ρ j)) (atLayer s j)).val = atLayer s (j-1)
  splits : ∀ i a, Covers s t i.val a.val (q.2.2 i a)

include hd in
theorem faithful_exists : ∃ q, Faithful s t q := by
  obtain ⟨qm,hm⟩ := nested_exists hd s t
  obtain ⟨qc,hc⟩ := bottom_exists hd s t
  let plan : s.profile.Plan := fun _ a => (split_exists hd s t a.2).choose
  exact ⟨(qm,qc,plan),hm,hc,fun _ a => (split_exists hd s t a.2).choose_spec⟩

theorem traverse_correct {q : s.profile.Ticket} (hq : Faithful s t q) {i a : ℕ}
    (hi : i ≤ levels s.H) (ha : a ∈ starts s.H s.profile.r i)
    {L : Mask V} (hL : Needed i a → read L = layer (read W) s.ρ a) :
    (d.traverse t W q i a L (atLayer s (stop s.H s.profile.r i a))).val = atLayer s (a-1) := by
  induction i generalizing a L with
  | zero =>
    rw [Data.traverse,stop_zero ha,show L = bits (layer (read W) s.ρ a) by
      rw [← hL (.inl rfl),bits_read]]
    rw [starts_zero] at ha
    exact hq.cuts a ha
  | succ i ih =>
    have hir : i ∈ range (levels s.profile.H) := mem_range.mpr hi
    have har : a ∈ starts s.profile.H s.profile.r (i+1) := ha
    rw [Data.traverse_succ _ _ _ _ _ _ hi har,hq.masks i hi]
    have hj := starts_nested (Nat.le_succ i) ha
    have he := stop_bounds ha
    apply walk_correct (atLayer s) hj he.2 _ _ le_rfl (he.1.trans (Nat.le_succ _))
    intro j hj' hjc
    refine ⟨interval_nested (Nat.le_succ i) ha hj' hjc,ih (by omega) hj' ?_⟩
    exact hq.splits ⟨i,hir⟩ ⟨a,har⟩ L (fun h => hL (.inr h)) j hj' hjc

include hd in
theorem run_correct (hne : (read W).Nonempty) : ∃ q, (d.run t W q).val = (bits (s.C 0),zero) := by
  obtain ⟨v,hv⟩ := hne
  have h1 := (s.positive v hv).trans (s.bounded v hv)
  have init : atLayer s s.H = (zero,W) := by
    have ea : active (read W) s.ρ s.H = read W := filter_eq_self.mpr s.bounded
    unfold atLayer
    rw [s.start,ea,bits_read]
    exact Prod.ext (Data.read_inj (by simp)) rfl
  have final : atLayer s 0 = (bits (s.C 0),zero) := by
    refine Prod.ext rfl ?_
    apply Data.read_inj
    simp only [atLayer,read_bits,read_zero]
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨hw,he⟩ := mem_active.mp hu
    exact Nat.not_le_of_lt (s.positive u hw) he
  have root : Needed (levels s.H) 1 → read W = layer (read W) s.ρ 1 := by
    rintro (he|h)
    · have hh := le_period_levels s.H
      rw [he,period_zero] at hh
      exact (filter_eq_self.mpr fun u hu =>
        le_antisymm ((s.bounded u hu).trans hh) (s.positive u hu)).symm
    exact (h rfl).elim
  obtain ⟨q,hq⟩ := faithful_exists hd s t
  have e := traverse_correct s t hq le_rfl (one_mem_starts h1 _ _) root
  rw [stop_root h1,init,show 1-1 = (0:ℕ) by rfl,final] at e
  refine ⟨q,?_⟩
  rw [Data.run,t.levels_eq]
  exact e

end Realize
end DFVS.Indexed
