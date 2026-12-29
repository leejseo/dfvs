import CutControl

/-! # Execution of the path controller for an entire stored path -/
namespace DFVS.Flat.CutControl
open Cslib.WordRAM
open Slots (width)
open CutLoad (Mode Path Query)
open Induce (Mem)
open Indexed (Mask zero Code)
open CutPath (selected includeSide exclude Meter meter)

variable {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {d : Indexed.Data V}
    {W S T U I D : Mask V} {r : Mode} {w l j v t : ℕ} {a : Config} {M N : Mem}

private theorem positive (a : Config) (w : ℕ) (b : Bank) :
    step w program (pc a 10 b) = .halt 1 :=
  step_halt (s := pc a 10 b) (i := 1) rfl

private theorem negative (a : Config) (w : ℕ) (b : Bank) :
    step w program (pc a 9 b) = .halt 0 :=
  step_halt (s := pc a 9 b) (i := 0) rfl

theorem control (hd : d.Valid) (hw : Fits w 2) (hl : Fits w l) (hj : Fits w j)
    (first : r = .cut → a.gate = false) (gate : r = .gate → a.gate = true)
    (h : Path a.q key d W S T U a.p l I D j M N r) (v t : ℕ) :
    Result w a key d W S T U (port r) ⟨M,l,j,v,t⟩ N (d.path W S T U a.p l I D j).val
      ((meter d W S T U a.p l I D j).ram + CutLoad.excess d r + extra r) := by
  induction l generalizing I D j M r v t with
  | zero =>
    have price := queryFee_le d W S T U a.p I D r
    rw [Indexed.Data.path,meter]
    have start := go_query (w := w) h first gate 0 j v t
    cases e : (d.query W S T U a.p I D).val with
    | none =>
      rw [e] at start
      exact ⟨_,_,start.seq (.run (fail rfl)),rfl,negative _ _ _,by omega⟩
    | some A =>
      rw [e] at start
      exact ⟨_,_,start.seq (.run ((pass rfl).trans (leaf rfl))),rfl,positive _ _ _,by omega⟩
  | succ l ih =>
    have price := queryFee_le d W S T U a.p I D r
    obtain ⟨P,q,h⟩ := h
    have start := go_query (w := w) q first gate (l+1) j v t
    rw [Indexed.Data.path,Code.val_bind,meter]
    cases eq : (d.query W S T U a.p I D).val with
    | none =>
      rw [eq] at start h
      subst N
      exact ⟨_,_,start.seq (.run (fail rfl)),rfl,negative _ _ _,by dsimp only; omega⟩
    | some A =>
      rw [eq] at start h
      obtain ⟨R,x,h⟩ := h
      have run : Run w a 1 ⟨P,l+1,j,v,1⟩ 13 ⟨P,l+1,j,j%2,1⟩ 4 :=
        (pass rfl).trans (test (by exact Nat.succ_ne_zero l) hw)
      have scan : Trace w a key d W S T U 13 ⟨P,l+1,j,j%2,1⟩ 5
          ⟨R,l+1,j,j%2,(selected d A D).isSome.toNat⟩ (CutPath.scan d A D).ram :=
        .inspect rfl x
      have head := (start.seq (.run run)).seq scan
      simp only [Code.val_bind]
      cases hp : selected d A D with
      | none =>
        rw [hp] at h head
        subst N
        unfold selected CutPick.pivot at hp
        rw [hp]
        exact ⟨_,_,head.seq (.run (stop rfl)),rfl,positive _ _ _,by simp only [Meter.add]; omega⟩
      | some u =>
        rw [hp] at h head
        have mv : Run w a 5 ⟨R,l+1,j,j%2,1⟩ 12 ⟨R,l,j/2,j%2,1⟩ 4 :=
          descend rfl hj hl
        have next := ih (I := includeSide A j u) (D := exclude D j u) (j := j/2) (M := R)
          (r := .child) (hl.of_le (by omega)) (hj.of_le (by omega)) (by simp) (by simp) h (j%2) 1
        obtain ⟨z,n,g,mem,last,le⟩ := next
        have le' : queryFee d W S T U a.p I D r + 4 + (CutPath.scan d A D).ram + 4 + n + 1 ≤
            ((((CutPath.query d W S T U a.p I D).add (CutPath.scan d A D)).add (CutPath.mark d)).add
              (meter d W S T U a.p l (includeSide A j u) (exclude D j u) (j/2))).ram +
                CutLoad.excess d r + extra r := by
          simp only [Meter.add,CutPath.mark]
          simp only [CutLoad.excess,extra] at le
          omega
        have out : Result w a key d W S T U (port r) ⟨M,l+1,j,v,t⟩ N
            (d.path W S T U a.p l (includeSide A j u) (exclude D j u) (j/2)).val _ :=
          ⟨z,_,(head.seq (.run mv)).seq g,mem,last,le'⟩
        unfold selected CutPick.pivot at hp
        by_cases e : j%2 = 0 <;> simpa only [hp,includeSide,exclude,e,if_true,if_false,
          Code.val_bind,hd.materialize] using out

end DFVS.Flat.CutControl
