import WalkISAChoose
import WalkISARead

/-! # Feeding every label and constructing the next color table -/
namespace DFVS.Flat.WalkISA
open WalkCalls (Node)
open MaskLoad (Setup)
open Induce (Mem)
open Indexed (Code Mask State)
open Slots (BankAt Keep width)
open WalkState (Held)
open WalkSelect (Chosen)
open Shade (Colored)
variable {V : Type} [DecidableEq V] [Fintype V] {q h b i : ℕ} {M N : Mem}
  {key : V → ℕ} {d : Indexed.Data V} {W L : Mask V} {x : State V} (z : Node h b i)

def color : Job := { kind:=.color, depth:=i, size:=z.size, arg:=z.a }

def paint := colors z.label z.size ++ [color z]

omit [Fintype V] in
theorem prepare (hv : d.vol ≤ q) (hh : h ≤ q)
    (e : Colored q i M N key d W z.a z.label) :
    Batch q h b d M N (paint z) (5*z.size + (29+32*d.vs.length)) := by
  obtain ⟨P,u,t,feed₀,ok,go,eq,stop,cost⟩ := e.trace
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  obtain ⟨_,_,hi,sz⟩ := z.fields
  refine (feedAll hq (sz.trans hh) feed₀).seq (Batch.step ?_)
  intro w y hw _ m a
  subst P
  obtain ⟨v,r,f⟩ := tint_run (write:=true) (t:=t) (N:=N)
    (q:=q) (i:=i) (s:=z.size) (a:=z.a) ⟨a.toHeader,a.depth,a.size,a.arg⟩
    hv (hi.le.trans hh) (narrow hw) ⟨ok,u,go,eq,stop⟩
  exact ⟨v,_,r.trace,f,by omega⟩

theorem price (fit : z.size ≤ d.vs.length) :
    64+36*d.vs.length + selection z d W L x + (5*z.size + (29+32*d.vs.length)) ≤
      200*z.price d W L x := by
  simp only [selection,Node.price,Node.overhead,blendTime,gateTime,transfer,
    LinkProject.copyTime,LinkGate.cost]
  omega

end DFVS.Flat.WalkISA
