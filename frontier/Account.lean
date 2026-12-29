import Schedule

/-! # Width, total charge and the root output -/
namespace DFVS.Flat.Slots
open Cslib.WordRAM Indexed.RecControl
variable {n : ℕ} {es : List (Fin n × Fin n)}

theorem high {q f : ℕ} (hq : 0 < q) (hf : f ≤ 2*q) :
    stride q + f*stride q ≤ 42*(q*q) := by
  have h := Nat.mul_le_mul_right (stride q) hf
  unfold stride at *
  rw [show 2*q*(14*q) = 28*(q*q) by ring] at h
  have hqq : q ≤ q*q := Nat.le_mul_of_pos_left q hq
  omega

theorem root_path (he : es.Nodup) (k : ℕ) (M : Induce.Mem) :
    let q := n+es.length+1
    let t := InitControl.task he k
    Words (width q) M → GraphAt M Fin.val t.d (8*q) →
    ∃ N, Path q M N (events t) (64*t.search.time) ∧ Words (width q) N ∧
      Reply N Fin.val t.search.val (7*q) := by
  intro q t hm hg
  have hv : t.d.vol = q := by
    change (InitControl.graph es).vol = _
    simp [InitControl.graph,Indexed.Data.vol,q]
  have pos : 0 < q := Nat.succ_pos _
  have hn : Keys.Names (@Fin.val n) q :=
    ⟨fun _ _ h => Fin.ext h,fun v => by unfold q; omega⟩
  have hk : t.k ≤ q := (min_le_right k n).trans (by unfold q; omega)
  have hf : t.fuel ≤ 2*q := by
    rw [show t = InitControl.task he k from rfl,InitControl.task_fuel]
    unfold q InitControl.fuel
    omega
  obtain ⟨N,path,hw,_,hr⟩ := schedule t hn hv.le hk le_rfl (room pos hf)
    (high pos hf) M hm hg
  exact ⟨N,path.seq (.halt _),hw,hr⟩

/-- Prepay 64Q for root packing. The controller instruction count includes
the outer halt. Its port charges are replaced by the data path. -/
def total (he : es.Nodup) (k : ℕ) :=
  let t := InitControl.task he k
  64*(n+es.length+1) + InitControl.count n + Control.instructions t + 64*t.search.time

theorem total_le (he : es.Nodup) (k : ℕ) :
    total he k ≤ 80*work (InitControl.graph es) (InitControl.valid he) (min k n) := by
  have h := Control.accounting (InitControl.task he k)
  have h₁ : InitControl.count n ≤ 12 := by unfold InitControl.count; split <;> decide
  have h₂ : prelude (InitControl.graph es) = 2*(n+es.length+1)+2 := by
    rw [prelude_eq]
    simp only [InitControl.graph,List.length_finRange]
    omega
  rw [work,h₂,exact_count]
  change _ ≤ 80*(2*(n+es.length+1)+2+(InitControl.task he k).search.time)
  simp only [total]
  omega

theorem deadline (he : es.Nodup) (k : ℕ) :
    total he k ≤ 2^(k*logStar k+270*(k+1))*(n+es.length+1) := by
  let b := min k n
  have hb : b ≤ k := min_le_left _ _
  have h : work (InitControl.graph es) (InitControl.valid he) b ≤
      2^(b*logStar b+263*(b+1))*(n+es.length+1) := by
    simpa only [Indexed.Data.vol,InitControl.graph,List.length_finRange] using
      (solve_spec (InitControl.graph es) (InitControl.valid he) b).2.1
  refine (total_le he k).trans ((Nat.mul_le_mul_left _ h).trans ?_)
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul_right _ (show 80 ≤ 2^7 by decide)).trans ?_
  rw [← pow_add]
  have h' := Nat.mul_le_mul hb (logStar_mono hb)
  exact Nat.pow_le_pow_right (by decide) (by omega)

end DFVS.Flat.Slots
