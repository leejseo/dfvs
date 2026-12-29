import RowPlan

/-! # Equality of the emitted requests and the indexed builder -/
namespace DFVS.Flat.RowControl
open Finset RamTicket Indexed RadixStep
open RadixList (Builder cells table)

variable {A : Type} {h b : ℕ} {p : Profile h b} (d : RamTicket.Meta p)

theorem table_order (f : A → Builder) (keys : Code (List A)) (g : A → List Request)
    (hf : ∀ a L, (f a L).val = g a ++ L) (L : List Request) :
    (table f keys L).val = keys.val.flatMap g ++ L := by
  rw [table,Code.val_bind]
  induction keys.val with
  | nil => rfl
  | cons a K ih =>
    rw [cells,RadixList.pair,Code.val_bind,hf,ih,List.flatMap_cons,List.append_assoc]

theorem sorted_keys (s : Finset ℕ) :
    ((univ : Finset ↥s).sort (· ≤ ·)).map Subtype.val = s.sort (· ≤ ·) := by
  apply List.Pairwise.eq_of_mem_iff _ (List.sortedLT_iff_pairwise.mp (sortedLT_sort _))
  · intro j
    simp
  rw [List.pairwise_map]
  exact List.sortedLT_iff_pairwise.mp (sortedLT_sort _)

theorem from_zero {n : ℕ} (m : ℕ) (he : m = n) :
    (fromZero m he).val.map Subtype.val = List.range n := by
  rw [fromZero_val,sorted_keys]
  exact List.Pairwise.eq_of_mem_iff (List.sortedLT_iff_pairwise.mp (sortedLT_sort _))
    List.pairwise_lt_range (by simp)

theorem from_one (n : ℕ) :
    (fromOne n).val.map Subtype.val = (List.range n).map (·+1) := by
  rw [fromOne_val,sorted_keys]
  apply List.Pairwise.eq_of_mem_iff (List.sortedLT_iff_pairwise.mp (sortedLT_sort _))
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (by intro x y h; exact Nat.succ_lt_succ h)
  · intro j
    simp only [mem_sort,mem_Icc,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨j-1,by omega,by omega⟩
    rintro ⟨k,hk,rfl⟩
    omega

theorem singletons (K : List A) (f : A → Request) :
    K.flatMap (fun a => [f a]) = K.map f := by
  induction K <;> simp_all

theorem mask_order (L : List Request) :
    (RadixList.masks d L).val = masks p (levels p.H-1) ++ L := by
  rw [RadixList.masks,table_order (A := ↥(range (levels p.H-1))) _ _ (fun a => [.pick (p.count a) (p.count (a+1))]) _ L]
  · rw [masks,← from_zero (d.L-1) (congrArg (·-1) d.levels_eq),List.map_map]
    simp [Function.comp_def]
    exact singletons _ _
  intro i R
  simp [RadixList.mask]

theorem cut_order (L : List Request) :
    (RadixList.cuts d L).val = cuts p p.H ++ L := by
  rw [RadixList.cuts,table_order (A := ↥(Icc 1 p.H)) _ _ (fun a => [.cut (p.z a)]) _ L]
  · rw [cuts]
    have e := congrArg (List.map (fun j => Request.cut (p.z j))) (from_one p.H)
    rw [List.map_map,List.map_map] at e
    simp [Function.comp_def] at e ⊢
    rw [← e]
    exact singletons _ _
  intro i R
  simp [RadixList.cut]

theorem slot_order (a : Request) (K : List A) :
    K.flatMap (fun _ => [a]) = List.replicate K.length a := by
  induction K with
  | nil => rfl
  | cons x K ih => rw [List.flatMap_cons,List.length_cons,List.replicate_succ,ih]; rfl

theorem block_order (i a : ℕ) (L : List Request) :
    (RadixList.split d i a L).val = block p i a ++ L := by
  rw [RadixList.split,RadixList.pair,Code.val_bind,
    table_order _ _ (fun _ => [.slot (i+1)]) (by intros; rfl),slot_order,finKeys_val,
    length_sort,card_univ,Fintype.card_fin]
  by_cases h : a = 1 <;> simp [RadixList.option,block,RowControl.option,h]

theorem row_order (i : ℕ) (L : List Request) :
    (table (fun a : ↥(starts p.H p.r (i+1)) => RadixList.split d i a)
      (d.rowKeys (i+1)) L).val = row p i ++ L := by
  rw [table_order (A := ↥(starts p.H p.r (i+1))) _ _ (fun a => block p i a) (fun a => block_order d i a),
    row,Meta.rowKeys_val,← sorted_keys,List.flatMap_map]

theorem plan_order (L : List Request) :
    (RadixList.plan d L).val = plan p (levels p.H) ++ L := by
  rw [RadixList.plan,table_order (A := ↥(range (levels p.H))) _ _ (fun i => row p i) (fun i => row_order d i),
    plan,← from_zero d.L d.levels_eq,List.flatMap_map]

theorem order (p : Profile h b) : (RadixList.build p).val = requests p := by
  rw [RadixList.build,Code.val_bind,RadixList.commands,RadixList.pair,Code.val_bind,
    mask_order,RadixList.pair,Code.val_bind,cut_order,plan_order,List.append_nil]
  rfl

end DFVS.Flat.RowControl
