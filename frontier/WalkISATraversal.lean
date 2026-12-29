import WalkISAChildren
import WalkISACert

/-! # The recursive plan has exactly the indicated control path -/
namespace DFVS.Flat.WalkISA
open Indexed (Code Mask State)
open WalkCalls (Node total ticket)
open Finset RamTicket
variable {h b i j a m c : ℕ} {p : Profile h b} {t : Meta p} {r : p.Ticket}
  {V : Type} [DecidableEq V] [Fintype V] {d : Indexed.Data V} {W : Mask V}
  {P : ℕ → Mask V} {x : State V} {u : Cursor}

set_option maxHeartbeats 1400000 in
theorem ordered (hd : d.Valid) (hs : (d.card W).val = h)
    (t : Meta p) (r : p.Ticket) (hi : i ≤ t.L) : traverse t r d W i := by
  have hn : h ≤ d.vs.length := by rw [← hs,Indexed.Data.val_card]; exact List.length_filter_le ..
  induction i with
  | zero =>
    intro j hj u entry P x
    rw [stop_zero hj] at entry
    rw [starts_zero,mem_Icc] at hj
    have hk : (t.del j).val ≤ b := by rw [t.del_val]; exact width_bound p ⟨j,mem_Icc.mpr hj⟩
    unfold Ordered
    rw [atLeaf t d W r P x hj,Indexed.Data.traverse,Indexed.Data.bottom,dif_pos hj]
    simp only [Code.val_bind,Code.val_pure]
    refine ⟨_,_,.leaf P j ⟨hj.1,hj.2.trans p.ht⟩ _ _ _ _ hk,.leaf hj entry,?_⟩
    simp only [weight,zero_add,one_mul,total,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,WalkRun.price]
    omega
  | succ i ih =>
    intro j hj u entry P x
    let c := stop p.H p.r (i+1) j
    have yes : i < t.L := hi
    let z := row t r yes hj
    let Q := (z.run d W (P j) x).val
    have l : j ≤ c := (stop_bounds hj).1
    obtain ⟨A,m,f,tour,le⟩ := descend (P:=Q) (x:=x) (m:=c+1-j) yes hj
      (ih (by omega)) (by omega) (by omega) (.inl ⟨rfl,rfl⟩)
      (fun _ h₁ h₂ => interval_nested (Nat.le_succ _) hj h₁ h₂)
    rw [show decide (t.L = i) = false from decide_eq_false (by omega)] at f
    unfold Ordered
    rw [atNode t d W r P x yes hj,t.last_val,Indexed.Data.traverse,dif_pos yes,Code.val_bind]
    have pos : (RamTicket.attach (t.start (i+1) j)).val.val = true := by simp [hj]
    rw [dif_pos pos,Code.val_bind,Code.val_bind,Code.val_bind,t.last_val]
    refine ⟨_,_,.branch z P f,.seq (.node yes hj entry) tour,?_⟩
    simp only [total,List.map_cons,List.sum_cons,WalkRun.price]
    exact Nat.add_le_add (weight_node (x:=x) hd hs z (P j)) le

theorem planned_route (hd : d.Valid) (hs : (d.card W).val = h) (r : Branch h b) :
    ∃ A, Proposed d W r A := by
  obtain ⟨p,r⟩ := r
  let t := (RamTicket.prepare p).val
  have eq := t.levels_eq
  by_cases hp : p.H = 0
  · have z : t.L = 0 := eq.trans (Nat.eq_zero_of_le_zero (levels_le (by rw [hp]; omega)))
    refine ⟨[],?_⟩
    unfold Proposed
    change Route d W true t.L (fun _ => W) (Indexed.zero,W)
      (WalkCalls.traverse t d W r t.L 1 (fun _ => W) (Indexed.zero,W)).requests
      (d.traverse t W r t.L 1 W (Indexed.zero,W)).val [] ∧ _
    rw [z,noLeaf t d W r _ _ (by omega),Indexed.Data.traverse,Indexed.Data.bottom,
      dif_neg (by omega)]
    refine ⟨.still ..,0,?_,Nat.zero_le _⟩
    unfold Path
    rw [if_pos hp]
    exact .stay _
  have one : 1 ≤ p.H := by omega
  have first : 1 ∈ starts p.H p.r t.L := one_mem_starts one _ _
  obtain ⟨A,n,a,mv,le⟩ := ordered hd hs t r le_rfl first .direct (fun _ => W) (Indexed.zero,W)
  rw [show decide (t.L = t.L) = true from decide_eq_true rfl] at a
  refine ⟨A,a,n,?_,?_⟩
  · unfold Path
    rw [if_neg hp]
    rw [eq,stop_root one] at mv
    exact mv
  · refine le.trans ?_
    change total (WalkRun.price d) (WalkCalls.ticket d W (⟨p,r⟩ : Branch h b)).requests ≤ _
    simp only [TicketSearch.fee,WalkRun.charge]; omega

end DFVS.Flat.WalkISA
