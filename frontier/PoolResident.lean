import CutFeed

/-! # Choosing a separator with resident request masks -/
namespace DFVS.Flat.CutLoad
open Induce (Mem)
open Slots (BankAt width Keep stride)
open Indexed (Mask Code zero)
open MaskLoad (Setup move)
open CutStage (start save stage)

variable {V : Type} [DecidableEq V] {d : Indexed.Data V} {key : V → ℕ} {M N P : Mem}
    {q p j : ℕ} {W C S U : Mask V}

def Archive (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (C : Mask V) :=
  ∃ A B P, Copy q M A key d C (20*q) 0 ∧
    DFVS.Flat.Copy.Copied (width q) A B (start q d) (save q) (Induce.arcs key d) ∧
    GuessIsolate.Built (width q) q (start q d) (stage q) 0 B P key d C ∧
    DFVS.Flat.Copy.Copied (width q) P N (stage q) (start q d) (Induce.arcs key (d.isolate C).val)

omit [DecidableEq V] in
theorem archive (s : Setup q M key d) (c : BankAt M key C (20*q))
    (o : CutStage.Opened q M N key d C) :
    Archive q M N key d C := by
  have := big s.hq
  obtain ⟨A,B,P,x,b,p,g⟩ := o.trace
  exact ⟨A,B,P,move s x (by omega) c (.inr (by omega)) (by omega),b,p,g⟩

theorem narrow (hq : 0 < q) (f : Keep M N (stride q) (42*(q*q))) : Keep M N (14*q) (24*q) := by
  have := Nat.le_mul_of_pos_left q hq
  exact f.sub le_rfl (by omega)

variable [Fintype V]

structure Chosen (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W C S U : Mask V) (p j : ℕ) : Prop where
  output : Setup q N key d
  keep : Keep M N (stride q) (42*(q*q))
  result : BankAt N key (d.chooseCut W C S U p j).val 0
  trace : let r := (d.isolate C).val
    ∃ X Y P, Archive q M X key d C ∧
      Path q key r W S zero U p (2*p) zero zero j X Y .cut ∧
      Pool.Finish q Y P key r (r.side W S zero U p j).val ∧
      CutStage.Closed q P N key d

theorem choose (s : Setup q M key d) (w : BankAt M key W (14*q))
    (c : BankAt M key C (20*q)) (u : BankAt M key U (21*q)) (l : BankAt M key S (22*q))
    (t : Pool.Computed q M N key d W C S U p j) : Chosen q M N key d W C S U p j := by
  obtain ⟨X,Y,P,x,y,a,b⟩ := t.trace
  have f := narrow s.hq x.keep
  have k : Setup q X key (d.isolate C).val :=
    ⟨s.hd.isolate C,s.hn,(d.isolate_vol C).trans s.hv,x.words,x.graph⟩
  have z := path k (.cut (w.frame s.hn.lt (f.sub le_rfl (by omega)))
    (l.frame s.hn.lt (f.sub (by omega) (by omega)))
    (u.frame s.hn.lt (f.sub (by omega) (by omega)))) y.trace
  exact ⟨⟨s.hd,s.hn,s.hv,t.words,t.graph⟩,t.keep,t.result,X,Y,P,archive s c x,z.1,a,b⟩

def charge (d : Indexed.Data V) (W C S U : Mask V) (p j : ℕ) :=
  Pool.charge d W C S U p j + 39*d.vs.length + 9

open CutPath (Meter extra)
theorem charge_le (hd : d.Valid) (W C S U : Mask V) (p j : ℕ) :
    charge d W C S U p j ≤ 30*(d.chooseCut W C S U p j).time := by
  let r := (d.isolate C).val
  obtain ⟨hq,hr,hc⟩ := CutPath.side_paid (hd.isolate C) W S zero U p j
  have iso := CutStage.paid d C
  have nv : r.vs.length = d.vs.length := by unfold r; rw [Indexed.Data.val_isolate]
  unfold extra at hc
  simp only [charge,Pool.charge,Meter.charge,Pool.meter,Indexed.Data.chooseCut,Code.time_bind]
  cases h : ((d.isolate C).val.side W S zero U p j).val <;>
    simp only [Pool.finishMeter,Meter.add,SccReset.cost,CutPath.boundary_eq,
      Indexed.Data.time_boundary,Code.time_pure] <;> unfold r at nv <;> omega

end DFVS.Flat.CutLoad
