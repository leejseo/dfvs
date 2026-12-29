import EndPoint

/-! # Program length and independence of excess word width -/
namespace DFVS.Flat.EndPoint
open Cslib.WordRAM
open Link (Segment)
open WalkISA

theorem call_size (A : Segment 108) (out : Fin TicketPatch.R) :
    (WalkISA.call A out).size = 94 + (12+2*(A.size+1)+2) := by
  change 94 + (12+2*(A.close 106).length+2) = _
  rw [Segment.close,List.length_append,Segment.length]
  rfl

theorem join_size {r} (A B : Segment r) : (A.seq B).size = A.size+B.size := rfl
theorem branch_size {r} (c : Cond r) (A B : Segment r) :
    (Segment.choose c A B).size = 1+B.size+1+A.size := rfl
theorem loop_size {r} (c : Cond r) (A : Segment r) :
    (Segment.repeatUntil c A).size = 1+A.size+1 := rfl

theorem linked_size {r R} (L : Link.Layout r R) (a : List (Link.Arg R)) (A : Segment r)
    (i : Fin r) (out : Fin R) :
    (Link.call L a (A.close i) 0 out).size = a.length+2*(A.size+1)+2 := by
  change a.length+2*(A.close i).length+2 = _
  rw [Segment.close,List.length_append,Segment.length]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem selector_size : LinkSelect.selector.size = 13764 := by
  have eq : LinkSelect.select.size = 2*GateMachine.program.length+(LinkSelect.call.size+1) := rfl
  rw [LinkSelect.selector,join_size,join_size,eq,LinkSelect.call,LinkWitness.program,linked_size]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem size : program.length = 100531 := by
  rw [program,EndAssembly.size]
  simp only [OuterLoop.full,WalkISA.worker,OuterLoop.traverse,OuterLoop.loop,OuterLoop.body,
    OuterLoop.endpoints,LeafLoop.program,LeafLoop.remove,ReadLoop.program,ReadLoop.arm,
    NodeLoop.program,NodeLoop.prepare,NodeLoop.read,NodeLoop.choose,NodeLoop.nest,
    NodeLoop.body,NodeLoop.next,NodeLoop.active,NodeLoop.select,NodeLoop.gate,
    NodeLoop.invoke,PaintLoop.program,PaintLoop.loop,PaintLoop.body,PaintLoop.transfer,
    vote,dispatch,join_size,branch_size,loop_size,call_size]
  simp only [if_true,Bool.false_eq_true,if_false,Kind.block,ResidentISA.block,
    ResidentISA.gate,ResidentISA.cut,ResidentISA.accept,ResidentISA.path,ResidentISA.choose,
    ResidentISA.reject,ResidentISA.archive,ResidentISA.restore,ResidentISA.worker,LinkPorts.exec,
    LinkSelect.full,LinkPath.program,WalkCheck.block,WalkCheck.cycles,WalkCheck.test,
    join_size,branch_size,linked_size]
  rw [selector_size]
  rfl


theorem widen {P : Program .standard 345} (hp : Link.Fixed P)
    {n k w w' t t' : ℕ} {es : List (Fin n × Fin n)}
    (a : EndSpec.Exact P es k w t) (hw : w ≤ w') (ht : t ≤ t') :
    EndSpec.Exact P es k w' t' := by
  obtain ⟨input,room,z,u,go,stop,_,_,_,l,out⟩ := a
  have wide := go.mono_width hp.2 hw
  have h := step_halt_mono_width (w':=w') stop
  have b := input.mono hw
  have final := (Executes.of_runs wide (Executes.halt h)).run_eq
  exact ⟨b,room.mono hw,z,u,wide,h,run_mono final (l.trans ht),fun _ r => EndSpec.pending wide r,
    wide.bounded_init b,l.trans ht,out⟩

theorem nonempty {n : ℕ} (es : List (Fin n × Fin n)) (k : ℕ) (hne : 0 < n+es.length) :
    let q := n+es.length+1
    EndSpec.Exact program es k (max (2*q.log2+12) (8*min k n+13))
      (2^(k*logStar k+304*(k+1))*(n+es.length)) := by
  apply widen fixed (dfvs es k) le_rfl
  apply le_trans (Nat.mul_le_mul_left _ (show n+es.length+1 ≤ 2*(n+es.length) by omega))
  rw [← Nat.mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos (by omega))

end DFVS.Flat.EndPoint
