import SccReset
import SccPass

/-!
# Two word-RAM searches on stored residual rows

The diagonal records can start at any address below the tables. Both
resets read those same records. The forward search consumes the reverse
search's finishing records in place. Only labels, stack and output
records need writable space.
-/
namespace DFVS.Flat.ResidualPass
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words WritesIn)
open SccStore (vector Space Table)
open SccReset (regs)
open private scan from SccReset

variable {V E : Type} {key : V → ℕ} {vs : List V} {L : List E}
  {g : Flow.Network V E} {f : E → ℕ} {q b i w : ℕ} {M N : Mem}

def entry (M : Mem) (vs : List V) (q b i : ℕ) : State 6 :=
  ⟨0,regs M i (i+2*vs.length) (b+6*q) 0⟩

def cost (vs : List V) (L : List E) :=
  2*(6*vs.length+2+SccPass.cost vs.length (2*L.length))

structure Cleared (w q b i : ℕ) (M N : Mem) (key : V → ℕ) (vs : List V) : Prop where
  words : Words w N
  frame : WritesIn M N (b+6*q) (b+7*q)
  zero : ∀ x, N (b+6*q+key x) = 0
  initial : (entry M vs q b i).data.Bounded w
  trace : ∃ y, Runs w SccReset.program (entry M vs q b i)
    ⟨6,regs N (i+2*vs.length) (i+2*vs.length) (b+6*q) y⟩ (6*vs.length+1)
  halt : run w SccReset.program (6*vs.length+2) (entry M vs q b i) = some (0,6*vs.length+2)

theorem reset (hv : RamFlow.Enum vs) (hn : Keys.Names key q) (hq : 0 < q)
    (hm : Words w M) (hi : i+2*vs.length ≤ b) (hw : Fits w (b+13*q))
    (hr : Block.HoldsList i (vector key vs) M) : ∃ N, Cleared w q b i M N key vs := by
  have init : (entry M vs q b i).data.Bounded w := by
    refine ⟨?_,hm⟩
    intro x
    fin_cases x <;> apply hw.of_le <;> simp [entry,regs] <;> omega
  obtain ⟨N,y,go,hz,fr⟩ := scan (x := 0) (h := b+6*q) vs hn rfl (by omega)
    (hw.of_le (by omega)) hr
  let e := i+2*vs.length
  have hh : step w SccReset.program ⟨6,regs N e e (b+6*q) y⟩ = .halt 0 :=
    step_halt (s := ⟨6,regs N e e (b+6*q) y⟩) (i := 0) rfl
  refine ⟨N,(go.bounded init).2,?_,fun v => hz v (hv.all v),
    init,⟨y,go⟩,(Executes.of_runs go (Executes.halt hh)).run_eq⟩
  intro z h
  exact fr z (fun v _ => by have := hn.lt v; omega)

private theorem diagonal (hi : i+2*vs.length ≤ b)
    (hr : Block.HoldsList i (vector key vs) M)
    {o : ℕ} (h : WritesIn M N (b+6*q) o) :
    Block.HoldsList i (vector key vs) N := by
  refine hr.frame fun z _ u => h _ (.inl ?_)
  rw [SccStore.length_vector] at u
  omega

variable [DecidableEq V]

def roots (g : Flow.Network V E) (f : E → ℕ) (vs : List V) (L : List E) :=
  (RamScc.pass vs (RamScc.tables g f L).rev vs.length (2*L.length)).work.out

structure Done (w q b i : ℕ) (M N : Mem) (key : V → ℕ) (g : Flow.Network V E)
    (f : E → ℕ) (vs : List V) (L : List E) : Prop where
  words : Words w N
  frame : WritesIn M N (b+6*q) (b+13*q)
  ranks : ∀ v, N (b+6*q+key v) = (RamScc.program g f vs L vs.length L.length).val v + 1
  trace :
    let n := vs.length
    let m := 2*L.length
    let t := RamScc.tables g f L
    ∃ A B C,
      Cleared w q b i M A key vs ∧
      SccPass.Done w q b (b+q) (i+2*n) (b+11*q) n m key t.rev vs A B ∧
      Cleared w q b i B C key vs ∧
      SccPass.Done w q b b (b+11*q) (b+13*q) n m key t.fwd (roots g f vs L) C N

variable [Fintype V] [Fintype E]

theorem execute (hv : RamFlow.Enum vs) (he : RamFlow.Enum L) (hn : Keys.Names key q)
    (hq : vs.length+2*L.length+1 ≤ q) (hm : Words w M) (hb : 0 < b)
    (hi : i+2*vs.length ≤ b) (hw : Fits w (b+13*q))
    (hr : Block.HoldsList i (vector key vs) M)
    (hf : Table key (RamScc.tables g f L).fwd b q b M)
    (hrev : Table key (RamScc.tables g f L).rev b q (b+q) M) :
    ∃ N, Done w q b i M N key g f vs L := by
  let n := vs.length
  let m := 2*L.length
  let t := RamScc.tables g f L
  let F := roots g f vs L
  have small : n+m+1 ≤ q := hq
  have limit : i+2*n ≤ b := hi
  have rev : Space w q b (b+q) (i+2*n) (b+11*q) :=
    ⟨hb,by omega,by unfold SccStore.tags; omega,hw.of_le (by omega),
      .inl (by unfold SccStore.tags; omega),by omega,le_rfl⟩
  have fwd : Space w q b b (b+11*q) (b+13*q) :=
    ⟨hb,le_rfl,by unfold SccStore.tags; omega,hw,.inr le_rfl,by omega,by omega⟩
  have passes := RamScc.passes hv.length (RamScc.residualRows g f he.length hv he)
  have len : F.length = n := passes.2.1
  obtain ⟨A,init⟩ := reset hv hn (by omega) hm hi hw hr
  have rows := rev.table hn hrev (init.frame.keep (.inl le_rfl))
  have input : Block.HoldsList (i+2*n-2*n) (vector key vs) A := by
    rw [Nat.add_sub_cancel]
    exact diagonal hi hr init.frame
  obtain ⟨B,first⟩ := SccPass.execute rev hn small hv.length.symm init.words rows rfl
    (by omega) input init.zero
  have save : WritesIn M B (b+6*q) (b+11*q) :=
    (init.frame.widen le_rfl (by omega)).trans first.frame
  obtain ⟨C,again⟩ := reset hv hn (by omega) first.words hi hw (diagonal hi hr save)
  have kept : WritesIn M C (b+6*q) (b+11*q) :=
    save.trans (again.frame.widen le_rfl (by omega))
  have forward := fwd.table hn hf (kept.keep (.inl le_rfl))
  have finished : Block.HoldsList (b+11*q-2*F.length) (vector key F) B := first.output
  rw [len] at finished
  have next := finished.frame (mem' := C) (fun z lo _ => again.frame z (.inr (by omega)))
  obtain ⟨N,last⟩ := SccPass.execute fwd hn small hv.length.symm again.words forward len
    (by omega) next again.zero
  refine ⟨N,last.words,(kept.widen le_rfl (by omega)).trans last.frame,?_,
    ⟨A,B,C,init,first,again,last⟩⟩
  intro v
  have seen : v ∈ (RamScc.pass F t.fwd n m).work.seen :=
    passes.2.2.2.all.symm ▸ Finset.mem_univ _
  rw [(RamScc.program_spec g f hv.length he.length hv he).1]
  exact (last.marks v).trans (if_pos ((RamScc.mem_seen _ _).mp seen))

/-- Actual interpreter replies of both resets and both searches. Both
searches output one diagonal pair per node, so their halt values delimit
the two finishing lists without a separate length scan. -/
theorem Done.measured (r : Done w q b i M N key g f vs L)
    (hv : RamFlow.Enum vs) (he : RamFlow.Enum L) :
    let n := vs.length
    let m := 2*L.length
    let z := 6*n+2
    let p := SccPass.cost n m
    let t := RamScc.tables g f L
    ∃ A B C x y,
      Cleared w q b i M A key vs ∧
      SccPass.Done w q b (b+q) (i+2*n) (b+11*q) n m key t.rev vs A B ∧
      Cleared w q b i B C key vs ∧
      SccPass.Done w q b b (b+11*q) (b+13*q) n m key t.fwd (roots g f vs L) C N ∧
      run w SccReset.program z (entry M vs q b i) = some (0,z) ∧
      run w SccStep.program p (SccPass.entry q b (b+q) (i+2*n) (b+11*q) n m vs A) =
        some (b+11*q-2*n,x) ∧
      run w SccReset.program z (entry B vs q b i) = some (0,z) ∧
      run w SccStep.program p (SccPass.entry q b b (b+11*q) (b+13*q) n m (roots g f vs L) C) =
        some (b+13*q-2*n,y) ∧ z+x+z+y ≤ cost vs L := by
  intro n m z p t
  obtain ⟨A,B,C,init,first,again,last⟩ := r.trace
  obtain ⟨x,hx,h₁⟩ := first.halt
  obtain ⟨y,hy,h₂⟩ := last.halt
  have hn : Fintype.card V = n := hv.length.symm
  have h := RamScc.passes hv.length (RamScc.residualRows g f he.length hv he)
  have l₁ : (RamScc.pass vs t.rev n m).work.out.length = n := h.2.1
  have l₂ : (RamScc.pass (roots g f vs L) t.fwd n m).work.out.length = n := by
    have s := h.2.2.2
    exact s.forest.size.trans (by rw [s.all,Finset.card_univ]; exact hn)
  have e₁ : SccPass.result vs t.rev n m (b+11*q) = b+11*q-2*n := by
    rw [SccPass.result,l₁]
  have e₂ : SccPass.result (roots g f vs L) t.fwd n m (b+13*q) = b+13*q-2*n := by
    rw [SccPass.result,l₂]
  rw [e₁] at h₁
  rw [e₂] at h₂
  refine ⟨A,B,C,x,y,init,first,again,last,init.halt,h₁,again.halt,h₂,?_⟩
  change z+x+z+y ≤ 2*(z+p)
  change x ≤ p at hx
  change y ≤ p at hy
  omega

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem cost_eq (vs : List V) (L : List E) :
    cost vs L = 100*vs.length+88*L.length+8 := by
  unfold cost SccPass.cost
  omega

omit [Fintype V] [Fintype E] in
theorem cost_le (g : Flow.Network V E) (f : E → ℕ) (vs : List V) (L : List E) :
    cost vs L ≤ 18*(RamScc.program g f vs L vs.length L.length).time := by
  rw [cost_eq,RamScc.program,RamScc.time_programFrom]
  omega

end DFVS.Flat.ResidualPass
