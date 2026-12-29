import Shade

/-! # Reading one color without a stream of vertex labels -/
namespace DFVS.Flat.Shade
open Cslib.WordRAM
open Induce (Mem)
open Indexed (Mask)
open Slots (WritesIn)
variable {a : Config} {w i x y z u l : ℕ} {M : Mem} {V : Type} {key : V → ℕ}

theorem one (lt : i+2 ≤ a.stop) (hw : Fits w a.stop) (hs : Fits w (u+a.base))
    (ht : Fits w (u+22*a.q)) (hr : M i = u) (hv : M (u+a.base) = l) :
    ∃ t ≤ 12, Run w a 17 ⟨M,i,0,x,y,z⟩ 17
      ⟨Function.update M (u+22*a.q) (decide (l = a.label)).toNat,i+2,0,
        u+22*a.q,l,(decide (l = a.label)).toNat⟩ t := by
  have start : Run w a 17 ⟨M,i,0,x,y,z⟩ 22 ⟨M,i,0,u+22*a.q,l,z⟩ 5 := by
    refine no (.eq 2 8) 30 rfl (show i ≠ a.stop by omega) ?_
    refine load 4 2 u rfl (by decide) hr ?_
    refine alu .add 5 4 9 (u+a.base) rfl (by decide) rfl hs ?_
    refine load 5 5 l rfl (by decide) hv ?_
    exact alu .add 4 4 13 (u+22*a.q) rfl (by decide) rfl ht (.refl _)
  have last (v : ℕ) : Run w a 26 ⟨M,i,0,u+22*a.q,l,v⟩ 17
      ⟨Function.update M (u+22*a.q) v,i+2,0,u+22*a.q,l,v⟩ 4 := by
    refine save 4 6 _ _ rfl rfl rfl ?_
    refine alu .add 2 2 1 (i+1) rfl (by decide) rfl (hw.of_le (by omega)) ?_
    refine alu .add 2 2 1 (i+2) rfl (by decide) rfl (hw.of_le lt) ?_
    exact jump 17 rfl (.refl _)
  by_cases e : l = a.label
  · rw [decide_eq_true e]
    refine ⟨5+6,by decide,start.trans ?_⟩
    exact yes (.eq 5 11) 25 rfl e (copy 6 1 1 rfl (by decide) rfl (last 1))
  · rw [decide_eq_false e]
    refine ⟨5+7,by decide,start.trans ?_⟩
    exact no (.eq 5 11) 25 rfl e (copy 6 0 0 rfl (by decide) rfl (jump 26 rfl (last 0)))

theorem forwardScan (L : List V) (hl : L.Nodup) (hk : Keys.Names key a.q)
    (hi : i+2*L.length = a.stop) (hs : a.stop ≤ 10*a.q)
    (hb : 24*a.q ≤ a.base) (hw : Fits w (a.base+a.q))
    (hr : Block.HoldsList i (Induce.words key (Induce.diag L)) M)
    (X : Mask V) (hv : ∀ v, decide (M (key v+a.base) = a.label) = X v) :
    ∃ N x' y' z' t, t ≤ 12*L.length ∧
      Run w a 17 ⟨M,i,0,x,y,z⟩ 17 ⟨N,a.stop,0,x',y',z'⟩ t ∧
      WritesIn M N (22*a.q) (23*a.q) ∧
      (∀ v ∈ L, N (key v+22*a.q) = (X v).toNat) ∧
      ∀ n, (∀ v ∈ L, n ≠ key v+22*a.q) → N n = M n := by
  induction L generalizing i x y z M with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at hi
    subst i
    exact ⟨M,x,y,z,0,le_rfl,.refl _,fun _ _ => rfl,by simp,fun _ _ => rfl⟩
  | cons u L ih =>
    obtain ⟨hu,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨first,_,tail⟩ :=
      (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    rw [List.length_cons,Nat.mul_succ] at hi
    have hit := hk.lt u
    obtain ⟨t,le,go⟩ := one (x:=x) (y:=y) (z:=z) (i:=i) (a:=a) (by omega)
      (hw.of_le (by omega)) (hw.of_le (by omega)) (hw.of_le (by omega)) first rfl
    rw [hv] at go
    let P := Function.update M (key u+22*a.q) (X u).toNat
    have fr : WritesIn M P (22*a.q) (23*a.q) :=
      fun _ e => Function.update_of_ne (by omega) _ _
    have rest := tail.frame (mem' := P) (fun _ _ up =>
      fr _ (.inl (by rw [Induce.length_words,List.length_map] at up; omega)))
    have more (v : V) : decide (P (key v+a.base) = a.label) = X v := by
      rw [fr _ (.inr (by omega)),hv]
    obtain ⟨N,x',y',z',t',le',go',fr',out,away⟩ := ih (i:=i+2) (x:=key u+22*a.q)
      (y:=M (key u+a.base)) (z:=(X u).toNat) hl (by omega) rest more
    refine ⟨N,x',y',z',_,by rw [List.length_cons]; omega,go.trans go',fr.trans fr',?_,?_⟩
    · intro v h
      rcases List.mem_cons.mp h with rfl|h
      · rw [away (key v+22*a.q) (fun w hw e => hu (hk.inj (Nat.add_right_cancel e) ▸ hw))]
        exact Function.update_self _ _ _
      · exact out v h
    · intro n hn
      rw [away _ (fun w hw => hn _ (.tail _ hw))]
      exact Function.update_of_ne (hn u (.head _)) _ _

end DFVS.Flat.Shade
