import GateResult
import WalkBlock
import ThinNest

/-! # What one split spends on its new table -/
namespace DFVS.Flat.WalkCalls.Node
open RamTicket
open Indexed (Mask State Code)
variable {V : Type} [DecidableEq V] [Fintype V] {h b i : ℕ}
  (z : Node h b i) (d : Indexed.Data V) (W L : Mask V) (x : State V)

def size := (attach (z.t.width i z.a)).val.val
def bound := (z.t.budget i z.a).val
def label (k : Fin z.size) :=
  z.split.2 (Fin.cast ((attach (z.t.width i z.a)).val.property.trans (z.t.width_val i z.a)) k)

def active := (d.materialize (Indexed.capM x.2 (d.nested z.t W z.r i).val)).val

def pick (T : Mask V) : Code (Mask V) :=
  if z.a = 1 then pure T else d.traceChoice W x.1 L T h b z.bound z.size z.split.1.val

def selected := (z.pick d W L x (z.active d W x)).val

omit [Fintype V] in
theorem fields :
    1 ≤ z.a ∧ z.a ≤ h ∧ i < h ∧ z.size ≤ h := by
  have hi := z.hi
  rw [z.t.levels_eq] at hi
  have ha := mem_starts.mp z.ha
  refine ⟨ha.1,ha.2.1.trans z.p.ht,hi.trans_le (level_bound z.p),?_⟩
  simp only [size,val_attach,z.t.width_val]
  exact size_bound z.p i ⟨z.a,z.ha⟩

theorem agrees : (z.run d W L x).val =
    (d.color (z.selected d W L x) z.a z.size z.label).val := by
  simp only [run,Indexed.Data.divideAt,Code.val_bind]
  rfl

def queryCost (T : Mask V) :=
  if z.a = 1 then 0 else GatePool.charge d W x.1 L T h b z.bound z.size z.split.1.val

theorem query_le (hd : d.Valid) (T : Mask V) :
    z.queryCost d W L x T ≤ 30*(z.pick d W L x T).time := by
  unfold queryCost pick
  split
  · exact Nat.zero_le _
  · exact GatePool.charge_le hd _ _ _ _ _ _ _ _ _

def overhead (d : Indexed.Data V) :=
  (12*d.vs.length+2) + (SccReset.cost d+Gates.cost .inter d) +
    2*(9*d.vs.length+2) + (2*d.vs.length+16*d.vs.length+2)

def price :=
  ThinNest.cost z.t d W z.r i + (z.t.budget i z.a).time + (z.t.width i z.a).time +
    z.queryCost d W L x (z.active d W x) + overhead d + 6

theorem price_le (hd : d.Valid) : z.price d W L x ≤ 30*(z.run d W L x).time := by
  have hn := ThinNest.cost_le z.t d W z.r i
  have hk := z.query_le d W L x hd (z.active d W x)
  simp only [run,Indexed.Data.divideAt,Code.time_bind,Indexed.Data.time_materialize,
    time_attach,Indexed.Data.color,Indexed.Data.time_list,Code.time_back,Code.time_pure]
  simp only [price,overhead,SccReset.cost,Gates.cost,Gates.pairs,Induce.diag,if_neg (by decide : Gates.Gate.inter ≠ .boundary),List.length_map]
  unfold pick active bound size at hk
  unfold active
  omega

end DFVS.Flat.WalkCalls.Node
