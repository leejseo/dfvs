import WalkISATicket

/-! # Placing a graph operation between the trial and digit windows -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open TicketPatch (R localWidth base joint)
open Induce (Mem)

def registers := LinkPorts.high 168 (by decide : 168+108+2 ≤ R)

def kept (i : Fin R) := i.val < 168 ∨ 278 ≤ i.val
def Away (y z : Data R) := ∀ i, kept i → z.regs i = y.regs i

variable {V : Type} {d : Indexed.Data V} {q K h b n k w : ℕ}
  {M N T D : Mem} {y z x : Data R} {u : Job} {f g : Data 108}

theorem Away.trans (a : Away x y) (b : Away y z) : Away x z :=
  fun i hi => (b i hi).trans (a i hi)

theorem fits (q K : ℕ) : width q ≤ localWidth q K := by unfold localWidth; omega

theorem largest (q K : ℕ) : 2^width q + 2^localWidth q K ≤ base q K :=
  (Nat.add_le_add_right (Nat.pow_le_pow_right Nat.two_pos (fits q K)) _).trans
    (Link.high_room le_rfl)

theorem localCell {i : ℕ} (h : Fits (localWidth q K) i) :
    joint q K T M D (2^width q+i) = M i := by
  have hi : Fits (localWidth q K+1) (2^width q+i) :=
    Link.address (largest q K) h
  exact (WorkMemory.low hi).trans (WorkMemory.high _ _ _ _)

theorem jointRoom (q K : ℕ) : 2^width q + 2^localWidth q K ≤ 2^(localWidth q K+2) :=
  (largest q K).trans (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _))

theorem joint_return {P : Program .standard 108} {args : List (Arg R)} {u : State 108} {v : ℕ}
    {out : Fin R} (hm : y.mem = joint q K T f.mem D)
    (hx : f.Bounded (localWidth q K)) (go : Runs (localWidth q K) P ⟨0,f⟩ u n)
    (r : Link.Return registers args out (localWidth q K) (2^width q) y u.data v z) :
    z.mem = joint q K T u.data.mem D := by
  funext i
  by_cases lo : i < 2^width q
  · rw [r.mem _ (.inl lo),hm]
    have e : i < base q K := by have := largest q K; have := Nat.two_pow_pos (localWidth q K); omega
    simp [joint,WorkMemory.pair,show i < 2^(localWidth q K+1) from e,lo]
  let j := i - 2^width q
  have eq : i = 2^width q + j := (Nat.add_sub_cancel' (le_of_not_gt lo)).symm
  by_cases hj : Fits (localWidth q K) j
  · rw [eq,r.words j hj,localCell hj]
  have hj' : 2^localWidth q K ≤ j := le_of_not_gt hj
  rw [r.mem _ (.inr (by omega)),hm]
  by_cases hi : i < 2^(localWidth q K+1)
  · have source := Link.source_outside hx go hj'
    rw [joint,joint,WorkMemory.low hi,WorkMemory.low hi,eq,WorkMemory.high,
      WorkMemory.high,source]
  simp [joint,WorkMemory.pair,hi]

theorem away_return {args : List (Arg R)} {v : ℕ} {out : Fin R}
    (tag : ¬kept out) (fr : Away y (Arg.eval y args))
    (r : Link.Return registers args out (localWidth q K) (2^width q) y f v z) :
    Away y z := by
  obtain ⟨m,_,e,_,rfl⟩ := r.data
  intro i hi
  have ne : i ≠ out := by intro eq; exact tag (eq ▸ hi)
  rw [Data.set_regs,Function.update_of_ne ne,e.regs i _ _,fr i hi]
  · unfold kept at hi
    intro h
    subst i
    exact (show ¬(kept registers.temp) by unfold kept; decide) hi
  · intro j eq
    have a := congrArg Fin.val eq
    change i.val = 168+j.val at a
    unfold kept at hi
    omega

structure Frame (q K h b : ℕ) (T M D : Mem) (d : Indexed.Data V) (y : Data R) : Prop where
  mem : y.mem = joint q K T M D
  qval : y.regs 21 = q
  vs : y.regs 22 = d.vs.length
  exp : y.regs 25 = width q
  es : y.regs 31 = d.es.length
  budget : y.regs 32 = b
  terminals : y.regs 33 = h
  ptr : y.regs 34 = 2^width q
  limit : h+b ≤ K
  hv : d.vol ≤ q
  hq : h ≤ q
  bq : b ≤ q
  bound : Words (localWidth q K) M

theorem Frame.next (p : Frame q K h b T M D d y) (e : Away y z) (m : z.mem = joint q K T N D)
    (hm : Words (localWidth q K) N) : Frame q K h b T N D d z :=
  ⟨m,(e 21 (.inl (by decide))).trans p.qval,(e 22 (.inl (by decide))).trans p.vs,
    (e 25 (.inl (by decide))).trans p.exp,(e 31 (.inl (by decide))).trans p.es,
    (e 32 (.inl (by decide))).trans p.budget,(e 33 (.inl (by decide))).trans p.terminals,
    (e 34 (.inl (by decide))).trans p.ptr,p.limit,p.hv,p.hq,p.bq,hm⟩

end DFVS.Flat.WalkISA
