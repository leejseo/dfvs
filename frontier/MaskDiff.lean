import MaskLoad

/-! # Pointwise difference and clearing below the diagonal -/
namespace DFVS.Flat.MaskLoad
open Cslib.WordRAM
open Induce (Mem)
open Slots (BankAt width)
open Indexed (Mask diff zero)
open private tick from Gates
open Gates (Bank Gate Run)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {M N : Mem}
    {w q i e a b c : ℕ} {X Y : Mask V}

private theorem subtract (hn : Keys.Names key q) (ha : Fits w (a+q)) (hb : Fits w (b+q))
    (hc : Fits w (c+q)) (he : Fits w e) (ca : c+q ≤ a) (cb : c+q ≤ b) (lo : c+q ≤ i)
    (L : List V) (nd : L.Nodup) (len : i+2*L.length = e)
    (hr : Block.HoldsList i (Induce.words key (Induce.diag L)) M)
    (hx : BankAt M key X a) (hy : BankAt M key Y b) (u v r t z : ℕ) :
    ∃ y, Run w .diff 0 ⟨M,i,e,a,b,c,u,v,r,t,z⟩ 15 y (15*L.length+1) ∧
      (∀ l ∈ L, y.mem (key l+c) = (diff X Y l).toNat) ∧
      ∀ f, (∀ l ∈ L, f ≠ key l+c) → y.mem f = M f := by
  induction L generalizing i M u v r t z with
  | nil =>
    have : i = e := by simpa using len
    subst i
    refine ⟨⟨M,e,e,a,b,c,u,v,r,t,z⟩,.single ?_,by simp,fun _ _ => rfl⟩
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 15) rfl,if_pos (by rfl)]
  | cons j L ih =>
    rw [List.length_cons,Nat.mul_succ] at len
    obtain ⟨hs,ht,tail⟩ :=
      (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have l := hn.lt j
    let x : Bank := ⟨M,i,e,a,b,c,u,v,r,t,z⟩
    have one := tick (x := x) (u := key j) (v := key j) .diff (X j) (Y j) false
      (by unfold x; dsimp; omega) he hs ht (ha.of_le (by dsimp [x]; omega))
      (hb.of_le (by dsimp [x]; omega)) (hc.of_le (by dsimp [x]; omega))
      (hx j) (hy j) (by intro h; contradiction)
    let P := Function.update M (key j+c) (diff X Y j).toNat
    have f : Slots.WritesIn M P c (c+q) := fun _ h => Function.update_of_ne (by omega) _ _
    have rest := tail.frame (mem' := P) fun z low _ => f z (.inr (by omega))
    obtain ⟨nj,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨y,go,bits,frame⟩ := ih (i := i+2) (by omega) nd (by omega) rest
      (hx.frame hn.lt (f.keep (.inr ca))) (hy.frame hn.lt (f.keep (.inr cb)))
      (diff X Y j).toNat (key j) (Y j).toNat (key j+c) (diff X Y j).toNat
    refine ⟨y,?_,?_,?_⟩
    · rw [List.length_cons,show 15*(L.length+1)+1 = 15+(15*L.length+1) by omega]
      exact one.trans go
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [frame (key k+c) (fun u hu he => nj ((hn.inj (Nat.add_right_cancel he)).symm ▸ hu))]
        exact Function.update_self _ _ _
      exact bits k hk
    · intro i hn
      rw [frame _ (fun v hv => hn v (List.mem_cons_of_mem _ hv))]
      exact Function.update_of_ne (hn j (by simp)) _ _

def entry (M : Mem) (q : ℕ) (d : Indexed.Data V) (a b c : ℕ) : Bank :=
  ⟨M,8*q,8*q+2*d.vs.length,a,b,c,0,0,0,0,0⟩

structure Minus (q : ℕ) (M N : Mem) (d : Indexed.Data V) (a b c : ℕ) : Prop where
  start : (entry M q d a b c).data.Bounded (width q)
  trace : ∃ y, Run (width q) .diff 0 (entry M q d a b c) 15 y (15*d.vs.length+1) ∧
    y.mem = N ∧ step (width q) (Gates.program .diff) ⟨15,y.data⟩ = .halt 1

theorem minus (h : Setup q M key d) (p : Publish.Written q M N key d (diff X Y) c)
    (hc : c+q ≤ 8*q) (hx : BankAt M key X a) (hy : BankAt M key Y b)
    (ha : c+q ≤ a) (hb : c+q ≤ b) (sa : a ≤ Pivot.base q) (sb : b ≤ Pivot.base q) :
    Minus q M N d a b c := by
  have f := h.hv
  have := h.hq
  unfold Indexed.Data.vol at f
  have he := h.small.of_le (show 8*q+2*d.vs.length ≤ 14*q by omega)
  obtain ⟨y,go,bits,frame⟩ := subtract h.hn (h.hw.of_le (by omega)) (h.hw.of_le (by omega))
    (h.small.of_le (by omega)) he ha hb hc d.vs h.hd.verts.nodup rfl h.hg.diagonal hx hy 0 0 0 0 0
  have eq := same (P := y.mem) h p hc (fun v => bits v (h.hd.verts.all v))
    (fun z neq => frame z (fun v _ => neq v))
  refine ⟨⟨?_,h.hm⟩,y,go,eq.symm,step_halt (s := ⟨15,y.data⟩) (i := 1) rfl⟩
  have := Pivot.low h.hq
  intro r
  fin_cases r <;> apply h.hw.of_le <;> simp [Bank.data,entry] <;> omega

theorem clear (h : Setup q M key d) (p : Publish.Written q M N key d zero c)
    (hc : c+q ≤ 8*q) (hx : BankAt M key X a)
    (ha : c+q ≤ a) (sa : a ≤ Pivot.base q) : Minus q M N d a a c := by
  have eq : diff X X = zero := by funext v; simp [diff,zero]
  rw [← eq] at p
  exact minus h p hc hx hx ha ha sa sa

end DFVS.Flat.MaskLoad
