import WalkISAPort

/-! # One real call at the scheduler width -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (width Words)
open TicketPatch (R localWidth joint)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {q K h b n k w : ℕ}
  {M N T D : Mem} {y z x : Data R} {u : Job} {f g : Data 108}
  {A : Segment 108} {out : Fin R}

def call (A : Segment 108) (out : Fin R) :=
  fresh.seq (Link.call registers assign (A.close 106) 0 out)

def dispatch (op : Kind) := call op.block 277

theorem call_good (h : A.Good) (out : Fin R) : (call A out).Good :=
  fresh_good.seq (Link.call_good _ _ (Segment.close_fixed h _) _ _)

theorem dispatch_good (op : Kind) : (dispatch op).Good := call_good op.good _

def Rest (y z : Data R) (out : Fin R) :=
  ∀ i, kept i → i ≠ out → z.regs i = y.regs i

theorem call_run (s : Frame q K h b T M D d y) (a : DataAt u y)
    (small : Small (localWidth q K) u) (good : A.Good) (out : Fin R)
    {P : ℕ → Prop} (action : ∀ x : Data 108, x.Bounded (localWidth q K) → x.mem = M →
      Input x d q h b u → ∃ z t, A.RunsTo (localWidth q K) x z t ∧
        z.mem = N ∧ t+1 ≤ n ∧ P (z.regs 106)) :
    ∃ z t, (call A out).RunsTo (localWidth q K+2) y z t ∧ t ≤ 108+2*n ∧
      z.mem = joint q K T N D ∧ Words (localWidth q K) N ∧ Rest y z out ∧ P (z.regs out) := by
  obtain ⟨m,g,mem,c,p⟩ := fresh_run (localWidth q K+2) y
  have f : Away y m := fun i hi => p i (by unfold kept at hi; omega)
  have sm := s.next f (mem.trans s.mem) s.bound
  have data : DataAt u m := ⟨(p _ (.inr (by decide))).trans a.depth,
    (p _ (.inr (by decide))).trans a.size,(p _ (.inr (by decide))).trans a.rank,
    (p _ (.inr (by decide))).trans a.arg⟩
  have init := bounded sm data c small
  obtain ⟨v,t,e,eq,l,r⟩ := action _ init rfl (enter sm data)
  have code : Link.At (A.close 106) 0 (A.code 0 ++ [.halt 106]) := Link.At.whole _
  have last := code.right.single
  rw [A.length] at last
  have go := e code.left
  obtain ⟨z,w,post⟩ := Link.invoke (jointRoom q K) (Segment.close_fixed good 106).2
    (clean_safe sm) init (portView sm) go (step_halt (s:=⟨0+A.size,v⟩) last) out
  have j := joint_return sm.mem init go post
  rw [show (State.mk (0+A.size) v).data.mem = N from eq] at j
  refine ⟨z,_,g.seq w,?_,j,eq ▸ (go.bounded init).2,?_,post.reg.symm ▸ r⟩
  · rw [Link.ticks,show assign.length = 12 from rfl]; omega
  obtain ⟨o,_,e,_,rfl⟩ := post.data
  intro i hi ne
  rw [Data.set_regs,Function.update_of_ne ne,e.regs i _ _,portAway m i hi,f i hi]
  · intro he
    subst i
    exact (show ¬(kept registers.temp) by unfold kept; decide) hi
  · intro j eq
    have a := congrArg Fin.val eq
    change i.val = 168+j.val at a
    unfold kept at hi
    omega

theorem dispatch_run (s : Frame q K h b T M D d y) (a : DataAt u y)
    (small : Small (localWidth q K) u)
    (e : Acts q h b d M N u n) :
    ∃ z t, (dispatch u.kind).RunsTo (localWidth q K+2) y z t ∧ t ≤ 108+2*n ∧
      Frame q K h b T N D d z ∧ Away y z := by
  have width : wide q h b ≤ localWidth q K := by
    unfold wide RamTicket.wordBits localWidth
    have := s.limit
    omega
  obtain ⟨z,t,g,l,m,hs,r,_⟩ := call_run s a small u.kind.good 277
    (N:=N) (n:=n) (P:=fun _ => True) (fun x hx eq input => by
      obtain ⟨v,n,t,w,b⟩ := e width hx eq input
      exact ⟨v,n,t,w,b,trivial⟩)
  have f : Away y z := by
    intro i hi
    apply r _ hi
    intro eq
    subst i
    exact (show ¬kept 277 by unfold kept; decide) hi
  exact ⟨z,t,g,l,s.next f m hs,f⟩

end DFVS.Flat.WalkISA
