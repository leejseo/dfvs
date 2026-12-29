import Archive

/-!
# All calls in one memory

The proof is by induction on the depth allowance, allowing the saved
regions below the current depth to contain arbitrary earlier frames.
The tag sequence agrees with the one traversed by the RAM controller.
-/
namespace DFVS.Flat.Slots
open Cslib.WordRAM Induce Indexed.RecControl

variable {V : Type} {key : V → ℕ} {p : Indexed.Division V}
  {t : Indexed.RecControl.Task V} {q j k : ℕ} {M : Mem}

theorem leaf (hm : Words (width q) M) {x : Answer V}
    (he : branch t = .leaf x) (hr : Reply M key x (7*q)) :
    Target q j key t M := by
  have ht := task_spec t
  rw [he] at ht
  refine ⟨M,?_,hm,.refl _ _ _,?_⟩
  · rw [tree,he]
    exact (Path.leaf _).mono (Nat.zero_le _)
  · rw [ht.1]
    exact hr

theorem cheap (t : Indexed.RecControl.Task V) (X : Indexed.Mask V) :
    2*t.d.vol ≤ (t.induce X).time := by
  let _ := t.ty
  rw [Indexed.RecControl.Task.induce,(Indexed.Code.certify_spec _ _ _).2]
  simp only [Indexed.Data.induce,Indexed.Code.time_bind,Indexed.Code.time_keepMap,
    Indexed.Code.time_pure,Indexed.Data.vol]
  omega

def subkey (t : Indexed.RecControl.Task V) (key : V → ℕ) (X : Indexed.Mask V) :=
  @childKey V t.ty key X

theorem subnames (hn : Keys.Names key q) (t : Indexed.RecControl.Task V) (X : Indexed.Mask V) :
    Keys.Names (subkey t key X) q :=
  ⟨fun _ _ h => Subtype.ext (hn.inj h),fun v => hn.lt v.val⟩

theorem fork (hs : Space (width q) q j) (hn : Keys.Names key q) (hv : t.d.vol ≤ q)
    (lim : j ≤ 42*(q*q)) (hk : t.k ≤ q) (ht : t.fuel ≠ 0) (hg : t.d.vs.isEmpty ≠ true) (he : t.split.val = some p)
    {T : Mem} (hw : Words (width q) T)
    (hp : Store.Parent T q key t.d p)
    (pre : Path q M T [.fork] (@SplitStart.charge V t.ty t.eq t.d t.k))
    (hf : WritesIn M T 0 (3*q))
    (wa : Works q (j+stride q) (subkey t key p.A) (t.child p.A p.budget))
    (wb : Works q (j+stride q) (subkey t key p.B) (t.child p.B p.budget)) :
    Target q j key t M := by
  let _ := t.ty
  let _ := t.eq
  let a := t.child p.A p.budget
  let b := t.child p.B p.budget
  have e : branch t = .fork ⟨t,p⟩ a b := by rw [branch,if_neg ht,if_neg hg,he]
  obtain ⟨U,save,wu,ku,hu⟩ := archive hs t.hd hn hv hw hp
  have hu' : Snapshot q j U key t.d p
      (children a (subkey t key p.A) b (subkey t key p.B)) := by
    unfold children subkey a b
    rw [Keys.child_pack,Keys.child_pack]
    exact hu
  obtain ⟨S,calls,ws,ks,ps,x,y⟩ := siblings hs t.hd hn hv (subnames hn t p.A)
    (subnames hn t p.B) (t.child_vol _ _) (t.child_vol _ _) wa wb wu hu'
  obtain ⟨N,merge,wn,kn,ans⟩ := finish hs t.hd hn hv ws ps lim t.k hk a.search.val b.search.val x y
  have h := task_spec t
  rw [e] at h
  obtain ⟨val,time⟩ := h
  refine ⟨N,?_,wn,?_,?_⟩
  · rw [tree,e,Tree.events]
    have path := pre.seq (save.seq (calls.seq merge))
    simp only [List.cons_append,List.nil_append,List.append_assoc] at path
    refine path.mono ?_
    rw [time,Indexed.RecControl.Task.prep,if_neg ht,if_neg hg,he]
    have h0 : SplitStart.charge t.d t.k ≤ 7*t.split.time := SplitStart.charge_le t.hd t.k
    have h1 := cheap t p.A
    have h2 := cheap t p.B
    simp only [Parent.join,a,b]
    omega
  · exact (hf.keep (.inr (by unfold stride; omega))).trans (ku.trans (ks.trans kn))
  · rw [val]
    exact ans

theorem schedule {V : Type} {key : V → ℕ} {j : ℕ} (t : Indexed.RecControl.Task V) (hn : Keys.Names key q)
    (hv : t.d.vol ≤ q) (hk : t.k ≤ q) (hj : stride q ≤ j)
    (hc : Fits (width q) (j+t.fuel*stride q))
    (hmax : j+t.fuel*stride q ≤ 42*(q*q)) : Works q j key t := by
  let _ := t.ty
  let _ := t.eq
  intro M hm ha
  by_cases ht : t.fuel = 0
  · exact leaf (x := none) hm (by rw [branch,if_pos ht]) (by intro _ h; contradiction)
  by_cases hg : t.d.vs.isEmpty = true
  · refine leaf (x := some Indexed.zero) hm (by rw [branch,if_neg ht,if_pos hg]) ?_
    intro a e v
    have h := t.hd.verts.all v
    rw [List.isEmpty_iff.mp hg] at h
    contradiction
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have space : Space (width q) q j :=
    ⟨hq,hj,hc.of_le (Nat.add_le_add_left
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ht)) _)⟩
  obtain ⟨T,go,hw,hf,hp⟩ := launch hm t.hd hn ha hv hk
  have path := Path.plan go
  change ∀ p, t.split.val = some p → _ at hp
  change Path q _ _ [if t.split.val.isSome then .fork else .leaf] _ at path
  have he : SplitStart.charge t.d t.k ≤ 7*t.split.time := SplitStart.charge_le t.hd t.k
  cases eq : t.split.val with
  | none =>
    have e : branch t = .leaf none := by rw [branch,if_neg ht,if_neg hg,eq]
    have h := task_spec t
    rw [e] at h
    obtain ⟨val,time⟩ := h
    rw [eq] at path
    refine ⟨_,?_,hw,hf.keep (.inr (by unfold stride; omega)),?_⟩
    · rw [tree,e]
      refine path.mono ?_
      rw [time,Indexed.RecControl.Task.prep,if_neg ht,if_neg hg,eq]
      simp only
      omega
    · rw [val]
      intro _ h
      contradiction
  | some p =>
    rw [eq] at path
    have hb : p.budget ≤ q := (Indexed.Data.split_budget (k := t.k) t.hd eq).trans hk
    have next (X : Indexed.Mask V) :
        j+stride q+(t.child X p.budget).fuel*stride q = j+t.fuel*stride q := by
      change _+(t.fuel-1)*stride q = _
      rw [Nat.add_assoc,Nat.add_comm (stride q),← Nat.succ_mul,show (t.fuel-1).succ = t.fuel by omega]
    refine fork space hn hv (by omega) hk ht hg eq hw (hp p eq) path hf ?_ ?_
    · exact schedule (t.child p.A p.budget) (subnames hn t p.A)
        ((t.child_vol _ _).trans hv) hb (Nat.le_add_left _ _) (by rw [next]; exact hc)
        (by rw [next]; exact hmax)
    · exact schedule (t.child p.B p.budget) (subnames hn t p.B)
        ((t.child_vol _ _).trans hv) hb (Nat.le_add_left _ _) (by rw [next]; exact hc)
        (by rw [next]; exact hmax)
termination_by t.fuel
decreasing_by all_goals change t.fuel-1 < t.fuel; omega

end DFVS.Flat.Slots
