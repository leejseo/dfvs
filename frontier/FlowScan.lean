import FlowSim

/-! # Refinement of the clearing and residual search loops -/
namespace DFVS.Flat.FlowLive
open Cslib.WordRAM (Fits Block)
open RamFlow FlowStep
open Induce (Mem)
open Function (update)

variable {V E : Type} [DecidableEq V] {x : Layout V E} {M N : Mem} {k p j : ℕ}
  {v : V} {z : Banks V E} {y : Option (Option (Dart E))} {T : Pending E}
  {L : List (Dart E)} {d : Dart E} {vs : List V}

def put (x : Layout V E) (M : Mem) (T : Pending E) (v : V) (p : ℕ) :=
  update (update M (x.arr v) p) (x.stack+T.length) (M (x.head+x.key v))

private theorem push (a : Space x) (fr : Frame x x.old M)
    (rows : ∀ v, x.row (x.old (x.head+x.key v)) (z.rows v))
    (flow : ∀ e, M (x.addr e) = z.flow e)
    (b : Marked x M z.parent) (t : PendingAt x M T)
    (hp : ParentWord x j y) (ht : T.length < x.vs.length) (v : V) (k : ℕ) :
    Live x (put x M T v j)
      (k,.scan (z.rows v::T),{z with parent := update z.parent v y}) := by
  have := a.limits
  have := a.location v
  refine ⟨fr.trans ((a.parWrite M v j).trans (a.stackWrite _ _ ht)),rows,?_,?_⟩
  · intro e
    have := a.range e
    change (put x M T v j) _ = z.flow e
    rw [put,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact flow _
  · refine And.intro (a.marked (a.setMark b hp v) ?_) ?_
    · intro u l h
      exact Function.update_of_ne (by omega) _ _
    rw [PendingAt]
    constructor
    · rw [put,Function.update_self,a.head_at v fr]
      exact rows v
    · apply t.frame
      intro u l h
      rw [put,Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

omit [DecidableEq V] in
private theorem advance (a : Space x) (h : Live x M (k,.scan ((d::L)::T),z))
    (hc : x.ptr j d) (ht : T.length < x.vs.length)
    (hj : M (x.stack+T.length) = j) :
    Live x (update M (x.stack+T.length) (M (j+1))) (k,.scan (L::T),z) := by
  have := a.limits
  obtain ⟨b,t⟩ : Marked x M z.parent ∧ PendingAt x M ((d::L)::T) := h.phase
  rw [PendingAt,hj,Layout.row,FlowData.Row] at t
  refine ⟨h.frame.trans (a.stackWrite _ _ ht),h.rows,?_,?_⟩
  · intro e
    have := a.range e
    rw [Function.update_of_ne (by omega)]
    exact h.flow _
  · refine And.intro (a.marked b ?_) ?_
    · intro u _ r
      exact Function.update_of_ne (by omega) _ _
    rw [PendingAt,Function.update_self,(a.cell h.frame hc).2]
    exact ⟨t.1.2,t.2.frame (fun u _ r => Function.update_of_ne (by omega) _ _)⟩

omit [DecidableEq V] in
private theorem ready (a : Space x) (h : Live x M (k,.scan T,z)) (hc : x.ptr j d)
    (u : Bank) (hm : u.mem = M) :
    (u.Usable j ∧ M (x.par+x.key (target x.g d)) = 0) ↔
      (usable x.g z.flow d && (z.parent (target x.g d)).isNone) = true := by
  obtain ⟨_,_,_,ha,hk,hd,_⟩ := (a.cell h.frame hc).1
  have mp : Marked x M z.parent := h.phase.1
  have mz := a.parent_zero (mp (target x.g d))
  unfold Layout.arr at mz
  have hf : M (x.addr d.2) = z.flow d.2 := h.flow _
  rw [Bank.Usable,hm,ha,hk,hd,hf,mz,usable]
  cases d.1 <;> simp

variable [Fintype V] [DecidableEq E]

theorem clearSim (a : Space x) (start : E → ℕ)
    (h : Live x M (k,.clear vs,z)) (hs : Safe x.g x.vs.length x.L.length p (k,.clear vs,z))
    (hs' : Safe x.g x.vs.length x.L.length p (step x.g x.vs x.L start (k,.clear vs,z))) :
    Sim x M (k,.clear vs,z) (step x.g x.vs x.L start (k,.clear vs,z)) := by
  have := a.limits
  have len : vs.length ≤ x.vs.length := hs.control
  obtain ⟨r,hb⟩ := h.phase
  cases vs with
  | nil =>
    rw [step] at hs' ⊢
    have one : [z.rows x.g.src].length ≤ x.vs.length := hs'.control.1
    have m : Marked x M z.parent := fun v => hb v (by simp)
    have g := push (z := z) (T := []) (y := some none) (j := 1) a h.frame h.rows h.flow m
      trivial rfl one x.g.src k
    refine ⟨_,?_,g⟩
    exact seed (b := bank x M (k,.clear [],z)) rfl (a.fitHead _) (a.fitParent _)
      (a.fit.of_le (by change x.stack+1 ≤ x.top; change 1 ≤ _ at one; omega))
  | cons v vs =>
    rw [step]
    rw [List.length_cons] at len
    have le : 2*(vs.length+1) ≤ x.stop := by unfold Layout.stop; omega
    let i := x.stop-2*(vs.length+1)
    have hi : i+2 = x.stop-2*vs.length := by unfold i; omega
    rw [List.length_cons] at r
    obtain ⟨hv,_,tail⟩ :=
      (Block.holdsList_cons_iff.mp r).imp_right Block.holdsList_cons_iff.mp
    let b := bank x M (k,.clear (v::vs),z)
    have go := FlowStep.clear (w := x.w) (b := b) (u := x.key v)
      (by change i ≠ x.stop; omega) hv (a.fit.of_le (by change i+2 ≤ x.top; omega)) (a.fitParent _)
    have loc := a.location v
    let N := update M (x.arr v) 0
    refine ⟨N,?_,h.frame.trans (a.parWrite M v 0),h.rows,?_,?_⟩
    · have he : b.clear (x.key v) =
          bank x N (k,.clear vs,{z with parent := update z.parent v none}) := by
        simp only [b,bank,cursor,depth,vertex,Bank.clear,List.length_cons]
        unfold i at hi
        rw [hi]
        rfl
      rw [he] at go
      exact go
    · intro e
      have := a.range e
      exact (Function.update_of_ne (by omega : x.addr e ≠ x.arr v) _ _).trans (h.flow e)
    · refine And.intro ?_ ?_
      · rw [← hi]
        refine tail.frame fun u _ hu => Function.update_of_ne ?_ _ _
        rw [Induce.length_words,List.length_map] at hu
        unfold i at *
        omega
      · intro u hu
        change ParentWord x (update M (x.arr v) 0 (x.arr u)) (update z.parent v none u)
        by_cases eq : u = v
        · subst u; rw [Function.update_self,Function.update_self]; rfl
        rw [Function.update_of_ne (show x.arr u ≠ x.arr v from
          fun e => eq (a.names.inj (Nat.add_left_cancel e))),Function.update_of_ne eq]
        exact hb u (by simp [hu,eq])

private theorem rowSim (a : Space x) (start : E → ℕ)
    (h : Live x M (k,.scan (L::T),z))
    (hs : Safe x.g x.vs.length x.L.length p (k,.scan (L::T),z))
    (hs' : Safe x.g x.vs.length x.L.length p (step x.g x.vs x.L start (k,.scan (L::T),z))) :
    Sim x M (k,.scan (L::T),z) (step x.g x.vs x.L start (k,.scan (L::T),z)) := by
  let b := bank x M (k,.scan (L::T),z)
  have ne : b.sp ≠ b.stack := by
    change x.stack+(T.length+1) ≠ x.stack
    omega
  have ht : T.length < x.vs.length := hs.control.1
  have wp : Fits x.w b.sp := a.fit.of_le (Nat.add_le_add_left ht _)
  have pos : b.sp-1 = x.stack+T.length := by
    change x.stack+(T.length+1)-1 = x.stack+T.length
    omega
  obtain ⟨marked,r,t⟩ : Marked x M z.parent ∧ x.row (M (x.stack+T.length)) L ∧ PendingAt x M T :=
    h.phase
  cases L with
  | nil =>
    rw [step]
    have tick := FlowStep.pop ne wp (by rw [pos]; exact r)
    have eq : b.pop = bank x M (k,.scan T,z) := by
      unfold Bank.pop
      rw [pos]
      rfl
    rw [eq] at tick
    exact ⟨M,tick,h.frame,h.rows,h.flow,marked,t⟩
  | cons d L =>
    let j := M (x.stack+T.length)
    let u := target x.g d
    have c : x.ptr j d := r.1
    have hj : b.mem (b.sp-1) = j := by rw [pos]; rfl
    have nz : j ≠ 0 := by
      have lo : x.head+x.q ≤ j := c.1
      have := a.pos
      omega
    have wf : Fits x.w (j+4) := by
      have := c.2.1
      exact a.fit.of_le (by unfold Layout.top; omega)
    let A := b.next j
    have next : Live x A.mem (k,.scan (L::T),z) := by
      unfold A Bank.next
      rw [pos]
      exact advance a h c ht rfl
    have hu : A.mem j = x.key u := (a.cell next.frame c).1.2.2.1
    have eq := ready a next c A rfl
    have wa := a.fitParent u
    rw [step] at hs' ⊢
    split
    · rename_i good
      rw [if_pos good] at hs'
      have sz : (L::T).length < x.vs.length := hs'.control.1
      have ws : Fits x.w (b.sp+1) := a.fit.of_le (by
        change x.stack+(T.length+1)+1 ≤ x.stack+x.vs.length
        rw [List.length_cons] at sz
        omega)
      have tick := FlowStep.fresh ne wp hj nz wf hu wa (eq.mpr good) (a.fitHead u) ws
      have out := push (z := z) (y := some (some d)) (j := j) (T := L::T)
        a next.frame next.rows next.flow next.phase.1 next.phase.2 c sz u k
      refine ⟨_,?_,out⟩
      have hp : x.stack+(T.length+1)+1 = x.stack+((T.length+1)+1) := by omega
      have stepEq : A.push (x.key u) j = bank x (put x A.mem (L::T) u j)
          (k,.scan (z.rows u::L::T),{z with parent := update z.parent u (some (some d))}) := by
        simp only [Bank.push,A,Bank.next,b,bank,depth,cursor,vertex,List.length_cons,hp]
        rfl
      rw [← stepEq]
      exact tick
    · rename_i bad
      exact ⟨_,FlowStep.skip ne wp hj nz wf hu wa (fun g => bad (eq.mp g)),next⟩

theorem scanSim (a : Space x) (start : E → ℕ)
    (h : Live x M (k,.scan T,z))
    (hs : Safe x.g x.vs.length x.L.length p (k,.scan T,z))
    (hs' : Safe x.g x.vs.length x.L.length p (step x.g x.vs x.L start (k,.scan T,z)))
    (hk : Fits x.w k) :
    Sim x M (k,.scan T,z) (step x.g x.vs x.L start (k,.scan T,z)) := by
  cases T with
  | cons L T => exact rowSim a start h hs hs'
  | nil =>
    let b := bank x M (k,.scan [],z)
    have m : Marked x M z.parent := h.phase.1
    have eq := a.parent_zero (m x.g.dst)
    have wa := a.fitParent x.g.dst
    rw [step]
    split
    · rename_i hz
      have ph := eq.mpr (Option.isNone_iff_eq_none.mp hz)
      exact ⟨M,FlowStep.success (b := b) rfl wa ph,h.frame,h.rows,h.flow,m⟩
    · rename_i hz
      have ph : M (x.arr x.g.dst) ≠ 0 := fun h => hz (Option.isNone_iff_eq_none.mpr (eq.mp h))
      split
      · rename_i hk0
        exact ⟨M,FlowStep.failure (b := b) rfl wa ph hk0,h.frame,h.rows,h.flow,m⟩
      · rename_i hk0
        exact ⟨M,FlowStep.augment (b := b) rfl wa ph hk0 hk,h.frame,h.rows,h.flow,m,trivial⟩

end DFVS.Flat.FlowLive
