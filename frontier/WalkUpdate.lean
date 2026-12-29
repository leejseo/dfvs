import WalkState

/-! # Inserting a cut and retiring its block -/
namespace DFVS.Flat.WalkState
open Slots (BankAt Words GraphAt Keep width stride)
open Indexed (Mask State diff cup)
open RegionStage (base Stage)
open Induce (Mem)
variable {V : Type} [DecidableEq V] {key : V → ℕ} {d : Indexed.Data V} {M N : Mem}
  {q : ℕ} {Z : Mask V} {x : State V}

def updateCost (d : Indexed.Data V) :=
  (SccReset.cost d + Gates.cost .union d) +
    (SccReset.cost d + Gates.cost .diff d) + 2*(9*d.vs.length+2)

def endpoints (d : Indexed.Data V) := SccReset.cost d + 2*(9*d.vs.length+2)

omit [DecidableEq V] in
theorem update_eq (d : Indexed.Data V) :
    updateCost d = 60*d.vs.length+12 ∧ endpoints d = 24*d.vs.length+6 := by
  simp [updateCost,endpoints,SccReset.cost,Gates.cost,Gates.pairs,Induce.diag]
  omega

def next (d : Indexed.Data V) (x : State V) (L Z : Mask V) : State V :=
  ((d.materialize (cup x.1 Z)).val,(d.materialize (diff x.2 L)).val)

structure Updated (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (x : State V) (L Z : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  state : Held q N key (next d x L Z)
  keep : Keep M N (stride q) (20*q)
  high : Keep M N (22*q) (42*(q*q))
  trace : ∃ B C D,
    Stage q key d M B (base q) (SccReset.cost d+Gates.cost .union d) (cup x.1 Z) ∧
    Stage q key d B C (base q+q) (SccReset.cost d+Gates.cost .diff d) (diff x.2 L) ∧
    Moved q C D key d (cup x.1 Z) (base q) (20*q) ∧
    Moved q D N key d (diff x.2 L) (base q+q) (21*q)

theorem update (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (hx : Held q M key x)
    (hz : BankAt M key Z 0) {L : Mask V} (hl : BankAt M key L (22*q)) :
    ∃ N, Updated q M N key d x L Z := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hqq : q ≤ q*q := Nat.le_mul_of_pos_left _ hq
  have := big hq
  obtain ⟨B,b⟩ := RegionStage.applyGate (c := base q) (Z := cup x.1 Z)
    hd hn hv hm hg .union hx.deleted hz
    (by omega) (by omega) le_rfl (by omega) (Gates.diagonal (g := .union) hd _ _ (by decide))
  have active := b.carry hn hx.active (by omega)
  have block := b.carry hn hl (by omega)
  obtain ⟨C,c⟩ := RegionStage.applyGate (c := base q+q) (Z := diff x.2 L)
    hd hn hv b.words b.graph .diff active block
    (by omega) (by omega) (by omega) (by omega) (Gates.diagonal (g := .diff) hd _ _ (by decide))
  have out := c.carry hn b.output le_rfl
  obtain ⟨D,e⟩ := move (b := 20*q) hd hn hv c.words c.graph out
    (.inr (by omega)) (.inl (by omega)) (by omega) (by omega)
  have dif := c.output.frame hn.lt (e.frame.keep (.inr (by omega)))
  obtain ⟨N,f⟩ := move (b := 21*q) hd hn hv e.words e.graph dif
    (.inr (by omega)) (.inl (by omega)) (by omega) (by omega)
  have kept := (b.keep.trans c.keep).sub (s := stride q) (t := 20*q)
    le_rfl (by omega)
  refine ⟨N,f.words,f.graph,?_,(kept.trans (e.frame.keep (.inl le_rfl))).trans
    (f.frame.keep (.inl (by omega))),
    ((b.keep.trans c.keep).sub (by unfold stride; omega) le_rfl).trans
      ((e.frame.keep (.inr (by omega))).trans (f.frame.keep (.inr (by omega)))),B,C,D,b,c,e,f⟩
  rw [next,hd.materialize,hd.materialize]
  exact ⟨e.result.frame hn.lt (f.frame.keep (.inl (by omega))),f.result⟩

end DFVS.Flat.WalkState
