import DFVS.RamWord
import DFVS.RamAddressLoad

/-!
# A direct-address input and output interface

Any contents of the scratch and return banks are permitted. The types
of the keys, vertices and output words are finite. The answer is read
at the original vertex offsets. The program does not need to keep the
previous contents of scratch memory.
-/
namespace DFVS.Indexed.WordRAM
open RamAddress Function Compression

variable {n : ℕ} (es : List (Fin n × Fin n)) (k : ℕ) (M : Scratch n)

def input : Code (Data (Fin n) × Scratch n) := do
  let L ← Data.vertices n n le_rfl
  let z ← dedup (pair (root n)) M es
  return (⟨L,z.2⟩,z.1)

theorem input_eq : (input es M).val.1 = (Data.load n es).val := by
  simp only [input,Code.val_bind,Code.val_pure,dedup_load]
  rfl

theorem input_time : (input es M).time = 2*n+2*es.length+7 := by
  simp only [input,Code.time_bind,Code.time_pure,dedup_time,(Data.vertices_spec n n le_rfl).2.2.2]
  omega

def fetch (m : Scratch n) : Mask (Fin n) := test (vertex (root n)) m

def output (d : Data (Fin n)) : Option (Mask (Fin n)) → Code (Option (Scratch n))
  | none => pure none
  | some X => do
    let ram ← tabulate (vertex (root n)) M d.vs (bit n ∘ X)
    return some ram

theorem output_spec {d : Data (Fin n)} (hd : d.Valid) (a : Option (Mask (Fin n))) :
    (output M d a).val.map fetch = a ∧ (output M d a).time ≤ 3*d.vol := by
  cases a with
  | none =>
    rw [output,Code.time_pure,Code.val_pure,Option.map_none]
    exact ⟨rfl,by have := d.vol_pos; omega⟩
  | some X =>
    simp only [output,Code.val_bind,Code.val_pure,Code.time_bind,Code.time_pure,
      Option.map_some,Option.some.injEq,tabulate_time]
    refine ⟨?_,by unfold Data.vol; omega⟩
    funext v
    have e := tabulate_lookup (vertex (root n)) M d.vs (bit n ∘ X) v (hd.verts.all v)
    simp only [fetch,test,e,comp_apply,(bit n).injective.eq_iff]
    cases X v <;> rfl


def execute : Code (Option (Scratch n)) := do
  let d ← (input es M).certify (fun x => x.1.Valid)
    ((input_eq es M).symm ▸ Data.load_valid n es)
  let x ← @Data.solveValid _ d.property.dictionary _ d.val.1 d.property oracleFree k
  output d.val.2 d.val.1 x

theorem execute_spec :
    Minimum (relation n es) k
      ⟨(execute es k M).val.map (read ∘ fetch),(execute es k M).time⟩ ∧
      (execute es k M).time ≤ bound n es.length k := by
  have hd : (input es M).val.1.Valid := (input_eq es M).symm ▸ Data.load_valid n es
  let z := ((input es M).certify (fun x => x.1.Valid) hd).val
  have hc := Code.certify_spec (input es M) (fun x => x.1.Valid) hd
  have he : z.val.1 = (Data.load n es).val := (congrArg Prod.fst hc.1).trans (input_eq es M)
  have hv : z.val.1.vol ≤ n+es.length+1 := by rw [he]; exact Data.load_vol n es
  have hr : z.val.1.rel = relation n es := by rw [he]; exact Data.load_rel n es
  have hdict : z.property.dictionary = (inferInstance : Fintype (Fin n)) := Subsingleton.elim _ _
  have hw := z.property.solveValid_spec oracleFree_spec k
  let r := z.val.1.solveValid z.property oracleFree k
  have hout := output_spec z.val.2 z.property r.val
  simp only [execute,Code.val_bind,Code.time_bind,hc.2,input_time]
  dsimp only [z] at hdict
  rw [hdict]
  constructor
  · rw [← Option.map_map]
    erw [hout.1,← hr]
    exact hw.1
  · let e := k*logStar k+263*(k+1)
    have hq : r.time ≤ 2^e*(n+es.length+1) := hw.2.trans (Nat.mul_le_mul_left _ hv)
    have hp : 32*(n+es.length+1) ≤ 2^e*(n+es.length+1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 5 ≤ e by unfold e; omega))
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show e+1 ≤ k*logStar k+264*(k+1) by unfold e; omega)))
    rw [pow_succ,mul_right_comm]
    change 2*n+2*es.length+7 + (r.time+(output z.val.2 z.val.1 r.val).time+1)+1 ≤ _
    have := hout.2
    omega


/-- End-to-end theorem with initially arbitrary memory. For a nonempty
input the time bound can be written with the factor n+m. -/
theorem physical (stack : Control.Bank (Size.bits ⟨n,es.length,k⟩)) :
    let s : Size := ⟨n,es.length,k⟩
    let z := boot (execute es k M) stack
    s.bits ≤ k*logStar k+282*(k+1)+3*(n+es.length+1).log2 ∧
    span n < 2^s.bits ∧ Injective s.address ∧
    ∃ t ≤ 2^(k*logStar k+264*(k+1))*(n+es.length+1),
      (0 < n+es.length → t ≤ 2^(k*logStar k+265*(k+1))*(n+es.length)) ∧
      (∀ i < t, let r := step^[i] z
        r.1.val = i ∧ r.2 ≠ .overflow ∧ ∀ y, r.2 ≠ .done y) ∧
      ∃ ans, (step^[t] z).2 = .done ans ∧
        (∀ B, ans = some B →
          let X := read (fetch B)
          X.card ≤ k ∧ FVS (relation n es) X ∧ ∀ Y, FVS (relation n es) Y → X.card ≤ Y.card) ∧
        (ans = none → ∀ Y, Y.card ≤ k → ¬ FVS (relation n es) Y) := by
  let s : Size := ⟨n,es.length,k⟩
  obtain ⟨⟨⟨hy,hn⟩,hm⟩,ht⟩ := execute_spec es k M
  have hf := exact_run _ stack (ht.trans_lt s.clock_fit)
  refine ⟨s.bitwidth,s.span_le.trans_lt s.offset_fit,s.separate,_,ht,?_,hf.2,_,
    hf.1,fun B he => ?_,fun he => hn (by simp [he])⟩
  · intro h
    refine ht.trans ((Nat.mul_le_mul_left _
      (show n+es.length+1 ≤ 2*(n+es.length) by omega)).trans ?_)
    rw [← mul_assoc,← pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  · have eq : (execute es k M).val.map (read ∘ fetch) = some (read (fetch B)) := by simp [he]
    exact ⟨(hy _ eq).1,(hy _ eq).2,hm _ eq⟩

end DFVS.Indexed.WordRAM
