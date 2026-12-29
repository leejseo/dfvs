import CutDrive

/-! # Initializing the resident path controller and linking its workers -/
namespace DFVS.Flat.CutControl
open Cslib.WordRAM
open Slots (width Words)
open CutLoad (Mode Path Query)
open Induce (Mem)
open Indexed (Mask zero Code)
open CutPath (selected)
open MaskLoad (Setup)

def mode (g : Bool) : Mode := if g then .gate else .cut

def entry (M : Mem) (p j : ℕ) : Bank := ⟨M,2*p,j,0,0⟩

def config {V : Type} (d : Indexed.Data V) (q p : ℕ) (g : Bool) : Config :=
  ⟨q,d.vs.length,d.es.length,p,g⟩

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V}
    {W S T U I D : Mask V} {g : Bool} {w p q j : ℕ} {a : Config} {M N : Mem}

theorem initial (s : Setup q M key d) (hp : p ≤ 2*q) (hw : width q ≤ w) (hj : Fits w j)
    (g : Bool) : ((entry M p j).data (config d q p g)).Bounded w := by
  have h := s.hv
  have := s.hq
  unfold Indexed.Data.vol at h
  have hh := s.small.mono hw
  refine ⟨?_,fun i => (s.hm i).mono hw⟩
  have := Bool.toNat_le g
  intro r
  fin_cases r <;> first | exact hj | (apply hh.of_le; simp [Bank.data,config,entry] <;> omega)

variable [Fintype V] [DecidableEq V]

structure Driven (w q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W S T U : Mask V) (p j : ℕ) (g : Bool) : Prop where
  initial : ((entry M p j).data (config d q p g)).Bounded w
  result : Result w (config d q p g) key d W S T U 0 (entry M p j) N
    (d.side W S T U p j).val ((CutPath.side d W S T U p j).ram + CutLoad.excess d (mode g) + 9)

theorem drive (s : Setup q M key d) (hp : p ≤ 2*q) (hw : width q ≤ w) (hj : Fits w j)
    (h : Path q key d W S T U p (2*p) zero zero j M N (mode g)) :
    Driven w q M N key d W S T U p j g := by
  have f := s.small.mono hw
  have := s.hq
  let a := config d q p g
  have first : mode g = .cut → a.gate = false := by cases g <;> simp [mode,a,config]
  have gate : mode g = .gate → a.gate = true := by cases g <;> simp [mode,a,config]
  obtain ⟨z,t,walk,mem,last,le⟩ :=
    control s.hd (f.of_le (by omega)) (f.of_le (show 2*p ≤ 14*q by omega)) hj first gate h 0 0
  have start : Run w a 0 (entry M p j) (port (mode g)) (entry M p j) 1 := by
    cases g <;> exact .single (step_jump (s := pc a 0 (entry M p j)) (t := 11) rfl)
  have e : extra (mode g) = 8 := by cases g <;> rfl
  simp only [e,a,config] at le
  refine ⟨initial s hp hw hj g,z,_,(Trace.run start).seq walk,mem,last,?_⟩
  unfold CutPath.side
  omega

variable {i k n : ℕ} {x y : Bank} {Q : Program .standard 12}

private theorem extend {s t : State 12} (r : Runs w program s t n) :
    Runs w (program++Q) s t n := by
  induction r with
  | refl => exact .refl _
  | tail s t _ _ r ih =>
    apply ih.tail
    unfold Next step at r ⊢
    cases eq : program[s.pc]? with
    | none => simp [eq] at r
    | some i =>
      have hl := (List.getElem?_eq_some_iff.mp eq).choose
      rwa [List.getElem?_append_left hl]

structure Handles (Q : Program .standard 12) (w : ℕ) (a : Config)
    (key : V → ℕ) (d : Indexed.Data V) (W S T U : Mask V) : Prop where
  query : ∀ (x : Bank) (N : Mem) (I D : Mask V) (r : Mode),
    (x.data a).Bounded w → (r = .cut → a.gate = false) → (r = .gate → a.gate = true) →
    Query a.q x.mem N key d W S T U a.p I D r →
    ∃ t ≤ queryFee d W S T U a.p I D r, Runs w (program++Q)
      (pc a (port r) x) (pc a 1 {x with mem := N, ok := (d.query W S T U a.p I D).val.isSome.toNat}) t
  inspect : ∀ (x : Bank) (N : Mem) (A D : Mask V), (x.data a).Bounded w →
    x.bit = x.j%2 → CutPath.Inspected a.q x.mem N key d A D x.j →
    ∃ t ≤ (CutPath.scan d A D).ram, Runs w (program++Q)
      (pc a 13 x) (pc a 5 {x with mem := N, ok := (selected d A D).isSome.toNat}) t

theorem Trace.link (h : Trace w a key d W S T U i x k y n) (hx : (x.data a).Bounded w)
    (work : Handles Q w a key d W S T U) :
    ∃ t ≤ n, Runs w (program++Q) (pc a i x) (pc a k y) t := by
  induction h with
  | run r => exact ⟨_,le_rfl,extend r⟩
  | query f g t => exact work.query _ _ _ _ _ hx f g t
  | inspect e t => exact work.inspect _ _ _ _ hx e t
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨_,l,s⟩ := ih₁ hx
    obtain ⟨_,r,t⟩ := ih₂ (s.bounded hx)
    exact ⟨_,Nat.add_le_add l r,s.trans t⟩


theorem Driven.link (h : Driven w q M N key d W S T U p j g)
    (work : Handles Q w (config d q p g) key d W S T U) :
    let a := config d q p g
    let o := (d.side W S T U p j).val
    ∃ z t, z.mem = N ∧ Runs w (program++Q) (pc a 0 (entry M p j)) (pc a (exitPC o) z) t ∧
      Executes w (program++Q) (pc a 0 (entry M p j)) o.isSome.toNat (t+1) ∧
      t+1 ≤ (CutPath.side d W S T U p j).ram + CutLoad.excess d (mode g) + 9 := by
  obtain ⟨z,t,g,last,halt,le⟩ := h.result
  obtain ⟨n,lt,trace⟩ := g.link h.initial work
  refine ⟨z,n,last,trace,Executes.of_runs trace (Executes.halt ?_),by omega⟩
  unfold step pc at halt ⊢
  rwa [List.getElem?_append_left (show exitPC (d.side W S T U p j).val < program.length by
    unfold exitPC; split <;> decide)]

end DFVS.Flat.CutControl
