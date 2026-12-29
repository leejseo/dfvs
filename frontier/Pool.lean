import CutPath

/-!
# The selected separator

On success evaluate the returned boundary in the isolated graph and
scatter it to bank zero. On failure clear a temporary bank and scatter
zeros. Restoring the original arcs never changes this answer.
-/
namespace DFVS.Flat.Pool
open Cslib.WordRAM
open Slots (Keep GraphAt BankAt Words width stride)
open Indexed (Mask Code zero)
open Pivot (base)
open CutStage (Stable)
open CutPath (Meter Paid boundaryCost extra)

variable {V : Type} [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ} {M N : Induce.Mem}
  {W C S U : Mask V} {q p j : ℕ}

def answer (d : Indexed.Data V) : Option (Mask V) → Mask V
  | none => zero
  | some a => (d.boundary a).val

def before (q : ℕ) : Option (Mask V) → ℕ
  | none => base q+6*q
  | some _ => base q

structure Finish (q : ℕ) (M N : Induce.Mem) (key : V → ℕ) (d : Indexed.Data V)
    (o : Option (Mask V)) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  stable : Stable q M N
  result : BankAt N key (answer d o) 0
  trace : ∃ P, (match o with
    | none => SccReset.Cleared (width q) q (base q) M P key d
    | some a => RegionStage.Stage q key d M P (base q) (boundaryCost d) (d.boundary a).val) ∧
    Scatter.Copied (width q) P N key d (answer d o) q (8*q) (before q o) 0

theorem finish (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (o : Option (Mask V))
    (ha : ∀ a, o = some a → BankAt M key a 0) : ∃ N, Finish q M N key d o := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have low := Pivot.low hq
  have hw : Fits (width q) (base q+7*q) := (NetMasks.room hq).of_le (by unfold base; omega)
  obtain ⟨P,pm,pg,stable,out,step⟩ :
      ∃ P, Words (width q) P ∧ GraphAt P key d (8*q) ∧ Stable q M P ∧
        BankAt P key (answer d o) (before q o) ∧
        (match o with
        | none => SccReset.Cleared (width q) q (base q) M P key d
        | some a => RegionStage.Stage q key d M P (base q) (boundaryCost d) (d.boundary a).val) := by
    cases o with
    | none =>
      obtain ⟨P,x⟩ := SccReset.execute hd hn hv hm hw low hg
      have := Slots.length_le key d
      refine ⟨P,x.words,Block.HoldsList.frame hg (fun i _ l => x.frame _ (.inl (by omega))),
        x.frame.keep (.inl (by omega)),?_,x⟩
      intro v
      rw [before,Nat.add_comm]
      exact x.zero v
    | some a =>
      obtain ⟨P,x⟩ := RegionStage.applyGate (c := base q) hd hn hv hm hg .boundary
        (ha a rfl) (ha a rfl) (by omega) (by omega) le_rfl
        (by unfold RegionStage.base; omega) (Gates.boundary hd a)
      exact ⟨P,x.words,x.graph,x.frame.keep (.inl le_rfl),x.output,x⟩
  have bounds : q ≤ before q o ∧ before q o+q ≤ base q+7*q := by
    cases o <;> rw [before] <;> omega
  obtain ⟨N,n⟩ := Scatter.copy (t := 0) hd hn.lt hn.inj (.inr (by omega)) (.inr (by omega))
    (hw.of_le (by unfold Indexed.Data.vol at hv; omega)) (hw.of_le bounds.2) (hw.of_le (by omega))
    pg.diagonal out
  refine ⟨N,n.fits pm (hw.of_le (by omega)),?_,?_,n.written,P,by cases o <;> exact step,n⟩
  · exact Block.HoldsList.frame pg fun _ l _ => n.frame _ (.inr (by omega))
  · exact stable.trans fun _ l _ => n.frame _ (.inr (by omega))

variable [Fintype V]

structure Computed (q : ℕ) (M N : Induce.Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W C S U : Mask V) (p j : ℕ) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  result : BankAt N key (d.chooseCut W C S U p j).val 0
  trace : let r := (d.isolate C).val
    ∃ X Y P, CutStage.Opened q M X key d C ∧
      CutPath.Computed q X Y key r W S zero U p (2*p) zero zero j ∧
      Finish q Y P key r (r.side W S zero U p j).val ∧
      CutStage.Closed q P N key d

theorem value (d : Indexed.Data V) (W C S U : Mask V) (p j : ℕ) :
    let r := (d.isolate C).val
    (d.chooseCut W C S U p j).val = answer r (r.side W S zero U p j).val := by
  simp only [Indexed.Data.chooseCut,Code.val_bind]
  cases ((d.isolate C).val.side W S zero U p j).val <;> rfl

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hp : p ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (W C S U : Mask V) (j : ℕ) :
    ∃ N, Computed q M N key d W C S U p j := by
  let r := (d.isolate C).val
  have hr := hd.isolate C
  have rv := (d.isolate_vol C).trans hv
  obtain ⟨X,x⟩ := CutStage.install hd hn hv hm hg C
  obtain ⟨Y,y⟩ := CutPath.execute hr hn rv hp x.words x.graph W S zero U (2*p) zero zero j
  obtain ⟨P,t⟩ := finish hr hn rv y.words y.graph (r.side W S zero U p j).val y.result
  have safe := y.stable.trans t.stable
  obtain ⟨N,n⟩ := CutStage.close hv t.words t.graph (x.saved.frame hv safe)
  refine ⟨N,n.words,n.graph,(x.keep.trans safe.keep).trans n.keep,?_,X,Y,P,x,y,t,n⟩
  rw [value]
  exact t.result.frame hn.lt (n.front.sub le_rfl (by omega))

theorem Computed.read (h : Computed q M N key d W C S U p j) :
    (fun v => decide (N (key v) = 1)) = (d.chooseCut W C S U p j).val := by
  funext v
  have e : N (key v) = ((d.chooseCut W C S U p j).val v).toNat := h.result v
  rw [e]
  cases (d.chooseCut W C S U p j).val v <;> rfl

theorem coverage (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hp : p ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (W C S U : Mask V) (hs : Indexed.read S ⊆ Indexed.read W)
    (hu : Indexed.read U ⊆ Indexed.read W) {Z : Finset V}
    (hz : Important d.rel (Indexed.read W) (Indexed.read C) (Indexed.read S) (Indexed.read U) Z)
    (hl : Z.card ≤ p) :
    ∃ j : Fin (4^p), ∃ N, Computed q M N key d W C S U p j.val ∧
      Indexed.read (fun v => decide (N (key v) = 1)) = Z := by
  obtain ⟨j,hj⟩ := hd.chooseCut_exists W C S U p hs hu hz hl
  obtain ⟨N,h⟩ := execute hd hn hv hp hm hg W C S U j.val
  exact ⟨j,N,h,h.read ▸ hj⟩

def finishMeter (d : Indexed.Data V) : Option (Mask V) → Meter
  | none => ⟨0,0,SccReset.cost d + (9*d.vs.length+2)⟩
  | some a => ⟨0,(d.boundary a).time,boundaryCost d + (9*d.vs.length+2)⟩

def meter (d : Indexed.Data V) (W C S U : Mask V) (p j : ℕ) : Meter :=
  let r := (d.isolate C).val
  let iso : Meter := ⟨0,(d.isolate C).time,CutStage.cost d C⟩
  (iso.add (CutPath.side r W S zero U p j)).add
    (finishMeter r (r.side W S zero U p j).val)

def charge (d : Indexed.Data V) (W C S U : Mask V) (p j : ℕ) :=
  (meter d W C S U p j).charge (d.chooseCut W C S U p j).time

theorem paid (hd : d.Valid) (W C S U : Mask V) (p j : ℕ) :
    Paid (meter d W C S U p j) (d.chooseCut W C S U p j).time 0 := by
  let r := (d.isolate C).val
  obtain ⟨hq,hr,hc⟩ := CutPath.side_paid (hd.isolate C) W S zero U p j
  have iso := CutStage.paid d C
  have nv : r.vs.length = d.vs.length := by unfold r; rw [Indexed.Data.val_isolate]
  unfold extra at hc
  simp only [meter,Indexed.Data.chooseCut,Code.time_bind]
  cases h : ((d.isolate C).val.side W S zero U p j).val <;>
    simp only [finishMeter,Meter.add,SccReset.cost,CutPath.boundary_eq,
      Indexed.Data.time_boundary,Code.time_pure] <;> unfold r at nv <;>
      constructor <;> dsimp only <;> omega

theorem charge_le (hd : d.Valid) (W C S U : Mask V) (p j : ℕ) :
    charge d W C S U p j ≤ 30*(d.chooseCut W C S U p j).time :=
  (paid hd W C S U p j).charge

end DFVS.Flat.Pool
