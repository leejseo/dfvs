import LinkRaise

/-! # Issuing one trial and resuming the subset scan -/
namespace DFVS.Flat.LinkCarry
open Cslib.WordRAM
open Link (At Segment Layout Frame View loc)
open LinkTrial (trial Header Keeps)
open Slots (width Words)
open WorkMemory (pair)
open Induce (Mem)
open Indexed (Mask)
open SubsetLoop (atPC)
variable {V : Type} {d : Indexed.Data V} {q i pc g j n h u b e a c r k : ℕ}
    {Q : Program .standard 48} {worker : Segment 48} {key : V → ℕ} {A B M N : Mem}
    {x y z : Data 48} {s t : State 7}

theorem redirect (f : Block Q pc worker) (st : Live q i g j d key s x A h) (hs : s.pc = 0) :
    ∃ y, Runs (width q+1) Q ⟨loc pc s.pc,x⟩ ⟨dispatch pc,y⟩ 2 ∧ Live q i g j d key s y A h := by
  have step : Next (width q) counter s ⟨11,s.data⟩ :=
    step_jump (s:=s) (by rw [hs]; rfl)
  have rm : 0+2^width q ≤ 2^(width q+1) := by rw [pow_succ]; omega
  obtain ⟨y,go,v,fr⟩ := f.linked.next rm fixed.2.2 st.small st.view step
  exact ⟨y,go,after st.header fr,preserve st fr v,(protect fr 47 (by decide)).trans st.saved,
    st.words,st.small,st.graph,v⟩

def restart (y : Data 48) := y.set 42 (y.regs 41)

theorem reset (f : Block Q pc worker) (y : Data 48) (w : ℕ) :
    Runs w Q ⟨site pc+(trial worker).size+1,y⟩ ⟨loc pc 1,restart y⟩ 2 := by
  obtain ⟨op,jp⟩ := f.back.cons.2.cons
  refine Relation.RelatesInSteps.head _
    ⟨site pc+(trial worker).size+1+1,restart y⟩ _ _ ?_ (.single (step_jump (s:=⟨site pc+(trial worker).size+1+1,restart y⟩) jp.single))
  exact step_op (s:=⟨site pc+(trial worker).size+1,y⟩) op rfl

theorem headerSet {a : Fin 48} (ha : 38 ≤ a.val) (h : Header y d q i g j) (v : ℕ) :
    Header (y.set a v) d q i g j := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  constructor <;> rw [Data.set_regs,Function.update_of_ne (by omega)] <;> assumption

theorem Live.restart (st : Live q i g j d key (atPC 0 M (4*q) e a c r) y A h) :
    Live q i g j d key (atPC 1 M (4*q) e e c r) (LinkCarry.restart y) A h := by
  have bound := SubsetLoop.reset (w:=width q) (M:=M) (i:=4*q) (e:=e)
    (j:=a) (a:=c) (b:=r)
  refine Live.rebuild (headerSet (by decide) st.header _) st.mem st.saved st.words
    (bound.bounded st.small) st.graph ?_ st.view.base
  intro p
  have regs := st.view.regs
  fin_cases p
  · exact regs 0
  · exact regs 1
  · exact regs 2
  · exact regs 3
  · exact regs 3
  · exact regs 5
  · exact regs 6

variable [DecidableEq V] [Fintype V] {I W : Mask V}

theorem Live.done (st : Live q i g j d key (atPC 0 M (4*q) e a c r) y A 0)
    (out : LinkTrial.Done q N B (LinkTrial.answer d W I j) y z) (hw : Words (width q) B)
    (p : LinkTrial.Checked q M N key d W g j I) :
    Live q i g j d key (atPC 0 N (4*q) e a c r) (z.set 47 (z.regs 31)) B
      (LinkTrial.bit (LinkTrial.answer d W I j)) := by
  have hg := st.graph.frame (N:=N) (fun u h => p.frame u (.inr (by omega)))
  refine Live.rebuild (headerSet (a:=47) (by decide) (st.header.frame out.frame) _) out.mem
    (by simp [out.bit]) hw ⟨st.small.1,p.words⟩ hg ?_
    ((out.frame 45 (by decide)).trans st.view.base)
  intro l
  have t := out.frame (layout.reg l) (by unfold LinkTrial.saved layout; simp)
  rw [Data.set_regs,Function.update_of_ne (by intro e; have := congrArg Fin.val e; change 38+l.val = 47 at this; omega),t]
  exact st.view.regs l

end DFVS.Flat.LinkCarry
