import PoolResident
import GatePool

/-! # Resident gate witnesses and all selector calls -/
namespace DFVS.Flat.GateResident
open Cslib.WordRAM
open Induce (Mem)
open Slots (BankAt width Keep stride)
open Indexed (Mask Code zero diff)
open MaskLoad (Setup move)
open Pivot (base)
open NetBuild (wireBase)
open GateMachine (Bank Config atPC program fee)
open CutLoad (big narrow)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {M N P : Mem}
    {q p j : ℕ} {W C L T S X B : Mask V}

structure Inputs (q : ℕ) (M : Mem) (key : V → ℕ) (W C L T : Mask V) : Prop where
  w : BankAt M key W (14*q)
  c : BankAt M key C (20*q)
  l : BankAt M key L (22*q)
  t : BankAt M key T (23*q)

theorem Inputs.frame (i : Inputs q M key W C L T) (hn : Keys.Names key q)
    (f : Keep M N (14*q) (24*q)) : Inputs q N key W C L T :=
  ⟨i.w.frame hn.lt (f.sub le_rfl (by omega)),i.c.frame hn.lt (f.sub (by omega) (by omega)),
    i.l.frame hn.lt (f.sub (by omega) (by omega)),i.t.frame hn.lt (f.sub (by omega) (by omega))⟩

variable [DecidableEq V] [Fintype V]

def Reach (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (S X : Mask V) :=
  ∃ A B C F P ok z,
    CutLoad.Copy q M A key d S q 0 ∧ CutLoad.Copy q A B key d X (base q) q ∧
    NetNodes.Built (width q) q (base q) B C key d ∧
    WalkBuild.Written (width q) q (wireBase q) C F key d S X ∧
    NetFlow.Forward q F P key d (d.walkNet S X) 0 0 ok z ∧
    WalkReach.Stored (width q) q (base q+20*q) P N key d (d.reach S X).val

theorem reach (s : Setup q M key d) (hs : BankAt M key S q)
    (hx : BankAt M key X (base q)) (r : WalkReach.Computed q M N key d S X) :
    Reach q M N key d S X := by
  have := big s.hq
  obtain ⟨F,P,ok,z,b,f,_,_,read⟩ := r.trace
  obtain ⟨A,B,C,a,y,n,w⟩ := b.trace
  exact ⟨A,B,C,F,P,ok,z,move s a (by omega) hs (.inr (by omega)) (by omega),
    move (s.step a (by omega)) y (by omega) (hx.frame s.hn.lt (a.frame.keep (.inr (by omega))))
      (.inr (by omega)) le_rfl,n,w,f,read⟩

structure Witness (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W C L T : Mask V) (p : ℕ) (B : Mask V) (j : ℕ) : Prop where
  input : BankAt M key B (6*q)
  stable : GateLive.Safe q M N
  result : let S := diff L C
    (d.witness W S T p B j).val = GateWitness.answer d S B (d.side W S T zero p j).val
  trace : let S := diff L C
    ∃ P, CutLoad.Path q key d W S T zero p (2*p) zero zero j M P .gate ∧
      match (d.side W S T zero p j).val with
      | none => N = P
      | some a => ∃ H R,
        RegionStage.Stage q key d P H (base q) (CutPath.boundaryCost d) (d.boundary a).val ∧
        Reach q H R key d S (d.boundary a).val ∧
        GateLive.Checked q R N key d B (GateWitness.projected d S a)

theorem witness (s : Setup q M key d) (i : Inputs q M key W C L T)
    (f : GateLive.Computed q M N key d W (diff L C) T p B j) : Witness q M N key d W C L T p B j := by
  obtain ⟨P,g,x⟩ := f.trace
  obtain ⟨t,e⟩ := CutLoad.path s (.gate i.w i.l i.c i.t) g.trace
  refine ⟨f.input,f.stable,f.result,P,t,?_⟩
  cases hx : (d.side W (diff L C) T zero p j).val with
  | none => rw [hx] at x; exact x
  | some a =>
    rw [hx] at x
    obtain ⟨H,R,u,v,b⟩ := x
    exact ⟨H,R,u,reach ⟨s.hd,s.hn,s.hv,u.words,u.graph⟩
      (u.carry s.hn e.s (by have := big s.hq; omega)) u.output v,b⟩

variable {w pc u t : ℕ} {a : Config} {b z : Bank}

inductive Trace (w : ℕ) (a : Config) (key : V → ℕ) (d : Indexed.Data V)
    (W C L T : Mask V) : ℕ → Bank → ℕ → Bank → ℕ → Prop where
  | run {pc u t : ℕ} {b z : Bank} (go : GateMachine.Run w a pc b u z t) :
      Trace w a key d W C L T pc b u z t
  | call {b : Bank} {N : Mem} {B : Mask V}
      (fits : (b.data a).Bounded w)
      (setup : Setup a.q b.mem key d)
      (masks : Inputs a.q b.mem key W C L T)
      (go : Witness a.q b.mem N key d W C L T a.p B b.v) :
      Trace w a key d W C L T 41 b 12
        {b with mem := N, u := (d.witness W (diff L C) T a.p B b.v).val.toNat}
        (fee d W (diff L C) T a.p B b.v)
  | seq {i j k n m : ℕ} {b y z : Bank} (x : Trace w a key d W C L T i b j y n)
      (r : Trace w a key d W C L T j y k z m) : Trace w a key d W C L T i b k z (n+m)

theorem replay (hn : Keys.Names key a.q) (hq : 0 < a.q) (hw : width a.q ≤ w)
    (i : Inputs a.q b.mem key W C L T) (hb : (b.data a).Bounded w)
    (go : GateMachine.Trace w a key d W (diff L C) T pc b u z t) :
    Trace w a key d W C L T pc b u z t ∧ Inputs a.q z.mem key W C L T := by
  have := big hq
  induction go with
  | run r f => exact ⟨.run r,i.frame hn (f.sub (by omega) (by omega))⟩
  | call g s =>
    exact ⟨.call hb s i (witness s i g),i.frame hn (Keep.sub g.stable (by omega) (by omega))⟩
  | seq s _ ih₁ ih₂ =>
    obtain ⟨x,d⟩ := ih₁ i hb
    obtain ⟨y,e⟩ := ih₂ d (s.bounded hw hb)
    exact ⟨x.seq y,e⟩

open private extend from GateMachine

def Handles (Q : Program .standard 17) (w : ℕ) (a : Config) (key : V → ℕ) (d : Indexed.Data V)
    (W C L T : Mask V) : Prop :=
  ∀ (x : Bank) (N : Mem) (B : Mask V),
    (x.data a).Bounded w → Setup a.q x.mem key d → Inputs a.q x.mem key W C L T →
    Witness a.q x.mem N key d W C L T a.p B x.v →
    ∃ n ≤ fee d W (diff L C) T a.p B x.v, Runs w (program++Q)
      (atPC a 41 x) (atPC a 12 {x with mem := N, u := (d.witness W (diff L C) T a.p B x.v).val.toNat}) n

theorem Trace.link {Q : Program .standard 17} (h : Trace w a key d W C L T pc b u z t)
    (work : Handles Q w a key d W C L T) :
    ∃ n ≤ t, Runs w (program++Q) (atPC a pc b) (atPC a u z) n := by
  induction h with
  | run go => exact ⟨_,le_rfl,extend go⟩
  | call f h i go => exact work _ _ _ f h i go
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨_,l,x⟩ := ih₁
    obtain ⟨_,r,y⟩ := ih₂
    exact ⟨_,Nat.add_le_add l r,x.trans y⟩

end DFVS.Flat.GateResident
