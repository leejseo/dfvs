import FlowSim

/-!
# Path reconstruction and flow updates in one memory

A predecessor word gives the exact dart cell that entered its vertex.
The path stack stores these pointers. On the forward traversal a pop
determines the unique flow word to update, including for a reverse dart.
-/
namespace DFVS.Flat.FlowLive
open Cslib.WordRAM (Fits)
open RamFlow FlowStep
open Induce (Mem)
open Function (update)

variable {V E : Type} {x : Layout V E} {M : Mem} {k p j : ℕ} {v : V}
  {z : Banks V E} {L : List (Dart E)} {d : Dart E}

/-- Appending the new pointer uses just the first word beyond the live
stack. The head and cell arrays, parent values and flow all survive. -/
private theorem pushPath (a : Space x) (h : Live x M (k,.back v L,z))
    (hp : x.ptr j d) (ht : L.length < x.vs.length) :
    Live x (update M (x.stack+L.length) j) (k,.back (origin x.g d) (d::L),z) := by
  have := a.limits
  obtain ⟨marks,path⟩ : Marked x M z.parent ∧ PathAt x M L := h.phase
  refine ⟨h.frame.trans (a.stackWrite M j ht),h.rows,?_,?_⟩
  · intro e
    have := a.range e
    rw [Function.update_of_ne (by omega)]
    exact h.flow _
  · refine And.intro (a.marked marks ?_) ?_
    · intro u _ r
      exact Function.update_of_ne (by omega) _ _
    rw [PathAt,Function.update_self]
    exact ⟨hp,path.frame fun u _ r => Function.update_of_ne (by omega) _ _⟩

/-- An exhausted path restarts the parent scan from the first vertex. -/
private theorem restartLive (h : Live x M (k,.send [],z)) (a : Space x) :
    Live x M (k,.clear x.vs,z) := by
  have marks : Marked x M z.parent := h.phase.1
  refine ⟨h.frame,h.rows,h.flow,?_⟩
  change PhaseAt x M z.parent (.clear x.vs)
  rw [PhaseAt,show x.stop-2*x.vs.length = x.i by unfold Layout.stop; omega]
  refine ⟨a.nodes.frame ?_,fun u _ => marks u⟩
  intro u _ r
  rw [Induce.length_words] at r
  simp only [Induce.diag,List.length_map] at r
  exact h.frame u (.inl (lt_of_lt_of_le r a.first))

private theorem updateFlow [DecidableEq E] (a : Space x)
    (h : Live x M (k,.send (d::L),z)) (y : ℕ) :
    Live x (update M (x.addr d.2) y)
      (k,.send L,{z with flow := update z.flow d.2 y}) := by
  have := a.limits
  have := a.range d.2
  obtain ⟨marks,path⟩ : Marked x M z.parent ∧ PathAt x M (d::L) := h.phase
  rw [PathAt] at path
  refine ⟨h.frame.trans (a.flowWrite M d.2 y),h.rows,?_,?_⟩
  · intro e
    change update M (x.addr d.2) y (x.addr e) = update z.flow d.2 y e
    by_cases he : e = d.2
    · subst e; simp
    rw [Function.update_of_ne (a.injective.ne he),Function.update_of_ne he]
    exact h.flow _
  · refine And.intro (a.marked marks ?_) (path.2.frame ?_)
    · intro u l _
      exact Function.update_of_ne (by omega) _ _
    · intro u l _
      exact Function.update_of_ne (by omega) _ _

private theorem backMemory (a : Space x) (h : Live x M (k,.back v L,z))
    (hp : x.ptr j d) :
    (bank x M (k,.back v L,z)).back j =
      bank x (update M (x.stack+L.length) j) (k,.back (origin x.g d) (d::L),z) := by
  obtain ⟨_,_,_,_,_,_,hu⟩ := (a.cell h.frame hp).1
  simp only [bank,Bank.back,vertex,cursor,depth,List.length_cons,hu,Nat.add_assoc]

private def amount (z : Banks V E) (d : Dart E) :=
  if d.1 then z.flow d.2+1 else z.flow d.2-1

private theorem value_eq (a : Space x) (h : Live x M (k,.send (d::L),z))
    (hp : x.ptr j d) : (bank x M (k,.send (d::L),z)).value j = amount z d := by
  obtain ⟨_,_,_,ha,_,hd,_⟩ := (a.cell h.frame hp).1
  have he : M (x.addr d.2) = z.flow d.2 := h.flow d.2
  simp only [bank,Bank.value,ha,hd,he,amount]
  cases d.1 <;> simp

private theorem sendMemory [DecidableEq E] (a : Space x) (h : Live x M (k,.send (d::L),z))
    (hp : x.ptr j d) :
    (bank x M (k,.send (d::L),z)).send j = bank x (update M (x.addr d.2) (amount z d))
      (k,.send L,{z with flow := update z.flow d.2 (amount z d)}) := by
  obtain ⟨_,_,_,ha,_,_,_⟩ := (a.cell h.frame hp).1
  rw [Bank.send,value_eq a h hp]
  simp only [bank,Bank.pop,depth,List.length_cons,vertex,cursor,ha,
    show x.stack+(L.length+1)-1 = x.stack+L.length by omega]

variable [Fintype V] [DecidableEq V] [DecidableEq E]

theorem backSim (a : Space x) (start : E → ℕ) (h : Live x M (k,.back v L,z))
    (_hs : Safe x.g x.vs.length x.L.length p (k,.back v L,z))
    (hs' : Safe x.g x.vs.length x.L.length p (step x.g x.vs x.L start (k,.back v L,z))) :
    Sim x M (k,.back v L,z) (step x.g x.vs x.L start (k,.back v L,z)) := by
  let b := bank x M (k,.back v L,z)
  have fit : Fits x.w (b.parent+b.v) := a.fitParent v
  have stop (hp : M (x.arr v) < 2) : Sim x M (k,.back v L,z) (k,.send L,z) := by
    exact ⟨M,FlowStep.beginSend fit hp,h.frame,h.rows,h.flow,h.phase⟩
  have mark : Marked x M z.parent := h.phase.1
  have w := mark v
  rw [step] at hs' ⊢
  cases hy : z.parent v with
  | none =>
    rw [hy] at w
    exact stop (by change M (x.arr v) = 0 at w; omega)
  | some val =>
    rw [hy] at w hs'
    cases val with
    | none => exact stop (by change M (x.arr v) = 1 at w; omega)
    | some d =>
      let j := M (x.arr v)
      have ptr : x.ptr j d := w
      have low : x.head+x.q ≤ j := ptr.1
      have min : 2 ≤ j := by have := a.pos; omega
      have wc : Fits x.w (j+5) := by
        have := ptr.2.1
        exact a.fit.of_le (by unfold Layout.top; omega)
      have len : L.length < x.vs.length := hs'.control
      have ws : Fits x.w (b.sp+1) := a.fit.of_le (by
        change x.stack+L.length+1 ≤ x.stack+x.vs.length
        omega)
      have tick := FlowStep.back (b := b) (p := j) fit rfl min wc ws
      refine ⟨_,?_,pushPath a h ptr len⟩
      rw [← backMemory a h ptr]
      exact tick

theorem sendSim (a : Space x) (start : E → ℕ) (h : Live x M (k,.send L,z))
    (hs : Safe x.g x.vs.length x.L.length p (k,.send L,z))
    (hs' : Safe x.g x.vs.length x.L.length p (step x.g x.vs x.L start (k,.send L,z)))
    (hm : Slots.Words x.w M) :
    Sim x M (k,.send L,z) (step x.g x.vs x.L start (k,.send L,z)) := by
  cases L with
  | nil =>
    rw [step]
    let b := bank x M (k,.send [],z)
    have eq : b.restart = bank x M (k,.clear x.vs,z) := by
      simp only [b,Bank.restart,bank,cursor,depth,vertex,List.length_nil,Layout.stop,
        Nat.add_sub_cancel]
    refine ⟨M,?_,restartLive h a⟩
    rw [← eq]
    exact FlowStep.restart rfl
  | cons d L =>
    let b := bank x M (k,.send (d::L),z)
    let j := M (x.stack+L.length)
    have ptr : x.ptr j d := h.phase.2.1
    have hcap : M (j+3) = x.g.cap d.2 := (a.cell h.frame ptr).1.2.2.2.2.1
    have wc : Fits x.w (j+4) := by
      have := ptr.2.1
      exact a.fit.of_le (by unfold Layout.top; omega)
    have len : (d::L).length ≤ x.vs.length := hs.control.1
    have ws : Fits x.w b.sp := a.fit.of_le (Nat.add_le_add_left len _)
    have ne : b.sp ≠ b.stack := by change x.stack+(L.length+1) ≠ x.stack; omega
    have hj : b.mem (b.sp-1) = j := by
      change M (x.stack+(L.length+1)-1) = M (x.stack+L.length)
      congr 1
    have fv : Fits x.w (b.value j) := by
      rw [show b.value j = amount z d from value_eq a h ptr]
      have hu : update z.flow d.2 (amount z d) d.2 ≤ x.g.cap d.2 := hs'.flow d.2
      rw [Function.update_self,← hcap] at hu
      exact (hm _).of_le hu
    have tick := FlowStep.send ne ws hj wc fv
    rw [step]
    refine ⟨_,?_,updateFlow a h (amount z d)⟩
    erw [← sendMemory a h ptr]
    exact tick

end DFVS.Flat.FlowLive
