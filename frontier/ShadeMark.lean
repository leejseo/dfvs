import Shade

/-! # One step of the reverse scan -/
namespace DFVS.Flat.Shade
open Cslib.WordRAM
open Induce (Mem)
variable {a : Config} {w i k x y z u : ℕ} {M : Mem}

def value (a : Config) (f : Fin a.s → ℕ) (k : ℕ) (b : Bool) :=
  if b then if h : k < a.s then f ⟨k,h⟩ + a.label else 0 else 0

def Digits (a : Config) (M : Mem) (f : Fin a.s → ℕ) :=
  ∀ j : Fin a.s, M (j.val+a.q) = f j

set_option maxHeartbeats 600000 in
theorem mark (f : Fin a.s → ℕ) (b : Bool)
    (lo : 8*a.q ≤ i) (hk : k < a.q) (hu : u < a.q) (ha : a.label ≤ a.q)
    (hw : Fits w (i+2)) (ht : Fits w (a.base+a.q)) (hd : Digits a M f)
    (hf : ∀ j, f j ≤ a.q) (hr : M i = u) (hv : M u = b.toNat) :
    ∃ t ≤ 16, Run w a 0 ⟨M,i+2,k,x,y,z⟩ 0
      ⟨Function.update M (u+a.base) (value a f k b),i,k+b.toNat,u,u+a.base,value a f k b⟩ t := by
  have start : Run w a 0 ⟨M,i+2,k,x,y,z⟩ 6 ⟨M,i,k,u,u+a.base,b.toNat⟩ 6 := by
    refine no (.eq 2 7) 16 rfl (show i+2 ≠ 8*a.q by omega) ?_
    refine alu .sub 2 2 1 (i+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
    refine alu .sub 2 2 1 i rfl (by decide) rfl (hw.of_le (by omega)) ?_
    refine load 4 2 u rfl (by decide) hr ?_
    refine alu .add 5 4 9 (u+a.base) rfl (by decide) rfl (ht.of_le (by omega)) ?_
    exact load 6 4 _ rfl (by decide) hv (.refl _)
  cases b with
  | false =>
    refine ⟨6+3,by decide,start.trans ?_⟩
    refine yes (.eq 6 0) 14 rfl rfl ?_
    exact save 5 6 0 _ rfl rfl rfl (jump 0 rfl (.refl _))
  | true =>
    by_cases h : k < a.s
    · rw [value,if_pos rfl,dif_pos h]
      refine ⟨6+8,by decide,start.trans ?_⟩
      refine no (.eq 6 0) 14 rfl (show 1 ≠ 0 by decide) ?_
      refine yes (.lt 3 10) 10 rfl h ?_
      refine alu .add 6 3 12 (k+a.q) rfl (by decide) rfl (hw.of_le (by omega)) ?_
      refine load 6 6 (f ⟨k,h⟩) rfl (by decide) (hd ⟨k,h⟩) ?_
      refine alu .add 6 6 11 (f ⟨k,h⟩+a.label) rfl (by decide) rfl
        (hw.of_le (by have := hf ⟨k,h⟩; omega)) ?_
      refine alu .add 3 3 1 (k+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
      exact save 5 6 _ _ rfl rfl rfl (jump 0 rfl (.refl _))
    · rw [value,if_pos rfl,dif_neg h]
      refine ⟨6+7,by decide,start.trans ?_⟩
      refine no (.eq 6 0) 14 rfl (show 1 ≠ 0 by decide) ?_
      refine no (.lt 3 10) 10 rfl h ?_
      refine copy 6 0 0 rfl (by decide) rfl ?_
      refine jump 13 rfl ?_
      refine alu .add 3 3 1 (k+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
      exact save 5 6 _ _ rfl rfl rfl (jump 0 rfl (.refl _))

end DFVS.Flat.Shade
