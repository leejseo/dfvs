import DFVS.RamArena
import DFVS.RamFlowWords
import DFVS.RamTicketWords
import DFVS.RamDivideBounds

/-!
# One width for the local computations

The only large counters depend on the parameter. The following
invariants are closed under both restrictions of a graph, decreasing a
budget, and reinserting a vertex in a compression call. A failed ticket
need not describe a valid sweep.
-/
namespace DFVS.Indexed
open Finset Cut.Net RamTicket

namespace Size
variable {s : Size} {V : Type} {d : Data V} {k b h : ℕ}

def Holds (s : Size) (x : ℕ) := x < 2^s.bits

theorem Holds.down {x y : ℕ} (hy : s.Holds y) (hx : x ≤ y) : s.Holds x := hx.trans_lt hy

theorem holds_small (s : Size) {x : ℕ} (hx : x ≤ s.volume+s.k+1) : s.Holds x := by
  apply Holds.down s.offset_fit
  have hy := Nat.le_self_pow (by decide : 2 ≠ 0) (s.volume+s.k+1)
  unfold stride
  omega

structure Scope (s : Size) (d : Data V) (k : ℕ) : Prop where
  data : d.Valid
  space : d.vol ≤ s.volume
  budget : k ≤ s.k

theorem root (n : ℕ) (es : List (Fin n × Fin n)) (k : ℕ) :
    Scope ⟨n,es.length,k⟩ (Data.load n es).val k :=
  ⟨Data.load_valid n es,Data.load_vol n es,le_rfl⟩

theorem Scope.fuel (h : s.Scope d k) : s.Holds (d.vs.length+d.es.length+k+1) :=
  s.holds_small (by have := h.space; have := h.budget; unfold Data.vol at *; omega)

theorem Scope.restrict (h : s.Scope d k) (A : Mask V) {j : ℕ} (hj : j ≤ k) :
    s.Scope (d.isolate A).val j :=
  ⟨h.data.isolate _,(d.isolate_vol _).trans h.space,hj.trans h.budget⟩

structure Parameters (s : Size) (h b : ℕ) : Prop where
  height : h ≤ s.k+1
  budget : b ≤ s.k

variable [Fintype V] [DecidableEq V]

theorem Scope.child (h : s.Scope d k) {r : Division V}
    (he : (d.split k).val = some r) (A : Mask V) :
    s.Scope (d.induce A).val r.budget := by
  refine ⟨h.data.induce _,le_trans ?_ h.space,(Data.split_budget h.data he).trans h.budget⟩
  simp only [Data.induce,Data.vol,Code.val_bind,Code.val_pure,Code.val_keepMap]
  exact Nat.succ_le_succ (Nat.add_le_add (List.length_filterMap_le _ _) (List.length_filterMap_le _ _))

/-- This is the call, if made, inside tryGuess after a successful tail
of restoreList. The list before that tail can be long. -/
theorem Scope.guess (hs : s.Scope d k) {j : ℕ} (hj : j ≤ k) (v : V) {L : List V}
    (hw : FVS (d.isolate (single v)).val.rel L.toFinset) {X : Mask V}
    (hx : ((d.isolate (single v)).val.restoreList oracleFree j L).val = some X)
    (I : Mask V) :
    let W := (d.materialize (cup (single v) X)).val
    let R := (d.materialize (diff W I)).val
    s.Parameters (d.card R).val (j-(d.card I).val) ∧
    s.Scope (d.isolate I).val (j-(d.card I).val) ∧ (d.card W).val ≤ s.k+1 := by
  have hc := (hs.data.isolate (single v)).restoreList_correct
    (oracleFree_spec V) hw j
  have hb := (hc.1 (read X) (by simp only [hx,Option.map_some])).1
  have hv := hj.trans hs.budget
  simp only [hs.data.materialize,hs.data.card,read_diff,read_cup,read_single,singleton_union]
  have he := (card_insert_le v (read X)).trans (Nat.succ_le_succ (hb.trans hv))
  exact ⟨⟨(card_le_card sdiff_subset).trans he,by omega⟩,hs.restrict _ (by omega),he⟩

theorem Parameters.fits (a : s.Parameters h b) {x : ℕ} (hx : RamTicket.Fits h b x) :
    s.Holds x := hx.trans_le (Nat.pow_le_pow_right (by decide)
      ((wordBits_le a.height a.budget).trans (by unfold bits exponent; omega)))

theorem Parameters.radix (a : s.Parameters h b) {p : ℕ} (hp : p ≤ h+b) :
    s.Holds (4^p) ∧ s.Holds (2*p) := by
  have hr : s.Holds (4^p) := by
    apply a.fits
    rw [show 4 = 2^2 by decide,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by unfold wordBits; omega)
  exact ⟨hr,hr.down (by rw [show 4 = 2^2 by decide,← pow_mul]; exact Nat.lt_two_pow_self.le)⟩

theorem Parameters.fields (a : s.Parameters h b) (p : Profile h b) (q : p.Ticket) :
    (∀ i, s.Holds ((q.1 i).val+1)) ∧
    (∀ j, s.Holds ((q.2.1 j).val+1)) ∧
    (∀ i u, s.Holds ((q.2.2 i u).1.val+1) ∧
      ∀ l, s.Holds (u.val+((q.2.2 i u).2 l).val)) := by
  refine ⟨fun i => (a.fits (mask_fits p i)).down (q.1 i).isLt,
    fun j => (a.fits (cut_fits p j)).down (q.2.1 j).isLt,fun i u =>
    ⟨(a.fits (option_fits p i u).2.2).down (q.2.2 i u).1.isLt,?_⟩⟩
  intro l
  have hx := ((q.2.2 i u).2 l).isLt.trans_le (period_bound p (mem_range.mp i.2))
  have hu := (mem_starts.mp u.2).2.1.trans p.ht
  have hy : h ≤ 2^(2*h) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  apply a.fits
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2*h+1 ≤ wordBits h b by unfold wordBits; omega))
  rw [pow_succ]
  omega


omit [DecidableEq V] [Fintype V] in
theorem Scope.flow_width (a : s.Scope d k) {p : ℕ} (hp : p ≤ 2*s.k+1) :
    d.flowWidth p ≤ s.bits := by
  have hl : d.vol.log2 < s.volume.log2+1 :=
    (Nat.log2_lt d.vol_pos.ne').mpr (a.space.trans_lt s.volume_fit)
  exact (d.flowWidth_le p).trans (by unfold bits exponent; omega)

theorem Scope.flow (a : s.Scope d k) {p : ℕ} (hp : p ≤ 2*s.k+1)
    (W S T U I D : Mask V) :
    let g := d.net W S T U p I D
    RamFlow.Fits g d.nodes.val d.wires.val (fun _ => 0) p s.bits ∧
    (∀ t, (d.flowTables W S T U p I D).val = some t →
      RamFlow.Fits g.reverse d.nodes.val d.wires.val t.1 0 s.bits) := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (a.flow_width hp)
  have hf := a.data.flow_words W S T U p I D
  exact ⟨RamFlow.fits_of_deadline a.data.nodes_enum a.data.wires_enum
      (fun e => (hf.1.capacity e).trans_le le) hf.1.initialFlow (hf.1.clock.trans_le le),
    fun t ht => RamFlow.fits_of_deadline a.data.nodes_enum a.data.wires_enum
      (fun e => ((hf.2.1 t ht).capacity e).trans_le le)
      (hf.2.1 t ht).initialFlow ((hf.2.1 t ht).clock.trans_le le)⟩

omit [DecidableEq V] in
theorem Scope.dimensions (a : s.Scope d k) {p : ℕ} (hp : p ≤ 2*s.k+1) :
    let n := d.nodes.val.length
    let m := d.wires.val.length
    s.Holds (2*n+2*m+3) ∧ s.Holds (RamFlow.deadline n m p) ∧ s.Holds (p+1) := by
  have hw := (d.flowWidth_fit p).trans_le
    (Nat.pow_le_pow_right (by decide) (a.flow_width hp))
  have hv := d.vol_pos
  have he := Nat.le_mul_of_pos_left d.vol (show 0 < p+1 by omega)
  have hl := Nat.le_mul_of_pos_right (p+1) hv
  have hd := d.dimensions (p := p) le_rfl
  rw [mul_assoc] at hw
  dsimp only at hd ⊢
  unfold Holds
  omega

theorem Scope.walk (a : s.Scope d k) (S X : Mask V) :
    RamFlow.Fits (d.walkNet S X) d.nodes.val d.wires.val (fun _ => 0) 0 s.bits := by
  have hp : 0 ≤ 2*s.k+1 := by omega
  apply RamFlow.fits_of_deadline a.data.nodes_enum a.data.wires_enum _
    (fun _ => Nat.zero_le _) (a.dimensions hp).2.1
  intro e
  have hm : (d.walkNet S X).cap e ≤ 1 := by
    rcases e with v|v|e|v|v <;> simp [Data.walkNet,Data.walkWire] <;> split <;> omega
  exact hm.trans_lt (a.dimensions hp).2.2

theorem Parameters.path (a : s.Parameters h b) (p : Profile h b)
    (i : ℕ) (j : ↥(starts p.H p.r (i+1))) :
    p.budgetAt i j + p.sizeAt i j ≤ 2*s.k+1 ∧
      s.Holds (4^(p.budgetAt i j+p.sizeAt i j)) ∧
      s.Holds (2*(p.budgetAt i j+p.sizeAt i j)) := by
  have hd := budget_bound p i j
  have hw := size_bound p i j
  have hh := a.height
  have hb := a.budget
  exact ⟨by omega,a.radix (by omega)⟩

end Size
end DFVS.Indexed
