import FlowRows
import FlowRun

/-!
# A flow call from node records, wire triples and an initial flow array

Construct both darts of each wire and start the search in the resulting
memory. The final flow words and the positive entries of the parent bank
represent the corresponding parts of the indexed halt state.
-/
namespace DFVS.Flat.FlowCall
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words)
open RamFlow (Banks)

variable {V E : Type} {g : Flow.Network V E} {key : V → ℕ}
  {vs : List V} {L : List E} {w q i c fb par b p k : ℕ} {M N P : Mem}
  {ok : Bool} {z : Banks V E} {start : E → ℕ}

def cost (vs : List V) (L : List E) (p : ℕ) :=
  FlowRows.cost vs L + FlowLive.cost vs L p

theorem cost_eq (vs : List V) (L : List E) (p : ℕ) :
    cost vs L p = 6*vs.length + 39*L.length + 30*((p+1)*(4*vs.length+2*L.length+3)) + 5 := by
  unfold cost FlowRows.cost FlowRows.clearCost FlowRows.linkCost FlowLive.cost FlowSetup.ticks
  omega

theorem cost_le (vs : List V) (L : List E) (p : ℕ) :
    cost vs L p ≤ 33*RamFlow.deadline vs.length L.length p := by
  have h : 4*vs.length+2*L.length+3 ≤ (p+1)*(4*vs.length+2*L.length+3) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos p)
  rw [cost_eq,RamFlow.deadline]
  omega

variable [DecidableEq V] [DecidableEq E]

/-- The stack starts immediately after the dart pool. -/
def layout (w q i fb par b : ℕ) (P : Mem) (key : V → ℕ) (g : Flow.Network V E)
    (vs : List V) (L : List E) : FlowLive.Layout V E :=
  ⟨g,key,FlowData.wire fb L,vs,L,P,i,fb,par,b,q,b+q+12*L.length,w⟩

structure Computed (w q i c fb par b : ℕ) (M N : Mem) (key : V → ℕ) (g : Flow.Network V E)
    (start : E → ℕ) (vs : List V) (L : List E) (p k : ℕ) (ok : Bool) (z : Banks V E) : Prop where
  words : Words w N
  flow : Block.HoldsList fb (L.map z.flow) N
  marks : ∀ v, 0 < N (par+key v) ↔ (z.parent v).isSome = true
  frame : ∀ u, u < fb ∨ (fb+L.length ≤ u ∧ u < par) ∨
    (par+q ≤ u ∧ u < b) ∨ b+q+12*L.length+vs.length ≤ u → N u = M u
  trace : ∃ P, FlowRows.Built w q b i c fb M P key g vs L ∧
    FlowLive.Done (layout w q i fb par b P key g vs L) start p N k ok z

theorem Computed.halt (h : Computed w q i c fb par b M N key g start vs L p k ok z) :
    ∃ P t, FlowRows.Built w q b i c fb M P key g vs L ∧
      FlowLive.Done (layout w q i fb par b P key g vs L) start p N k ok z ∧
      run w FlowStep.program (FlowLive.cost vs L p)
        (FlowLive.entry (layout w q i fb par b P key g vs L) start p) = some (ok.toNat,t) ∧
      FlowRows.cost vs L + t ≤ cost vs L p := by
  obtain ⟨P,a,h⟩ := h.trace
  obtain ⟨y,t,ht,go,_,stop⟩ := h.trace
  exact ⟨P,t+1,a,h,run_mono (Executes.of_runs go (Executes.halt stop)).run_eq ht,
    Nat.add_le_add_left ht _⟩

theorem execute [Fintype V] (hn : Keys.Names key q) (hv : RamFlow.Enum vs) (he : RamFlow.Enum L)
    (hm : Words w M) (nodes : Block.HoldsList i (Induce.words key (Induce.diag vs)) M)
    (wires : Block.HoldsList c (L.flatMap (NetLayout.record key g)) M)
    (flow : Block.HoldsList fb (L.map start) M)
    (hi : i+2*vs.length ≤ fb) (hc : c+3*L.length ≤ b)
    (hf : fb+L.length ≤ par) (hp : par+q ≤ b) (hb : 5 ≤ b)
    (hw : Fits w (b+q+12*L.length+vs.length)) (hk : Fits w p)
    (cap : ∀ e, start e ≤ g.cap e) (out : RamFlow.run g vs L start p RamFlow.blank = (k,.halt ok,z)) :
    ∃ N, Computed w q i c fb par b M N key g start vs L p k ok z := by
  obtain ⟨P,linked⟩ := FlowRows.execute (fb := fb) hn hv he hm nodes wires
    (by omega) hc (by omega) (by omega) (hw.of_le (by omega))
  have records : Block.HoldsList i (Induce.words key (Induce.diag vs)) P := by
    apply Block.HoldsList.frame nodes
    intro u _ hu
    rw [Induce.length_words,Induce.diag,List.length_map] at hu
    exact linked.frame _ (.inl (by omega))
  have initial : ∀ e, P (FlowData.wire fb L e) = start e := by
    intro e
    have h := FlowSetup.wire_range fb he e
    exact (linked.frame _ (.inl (by omega))).trans ((FlowSetup.holds_iff _ _ he _).mp flow e)
  let x := layout w q i fb par b P key g vs L
  have space : FlowLive.Space x := by
    refine ⟨hn,FlowSetup.wire_injective fb he,FlowSetup.wire_range fb he,records,
      hi,hf,hp,?_,?_,?_,hw⟩
    all_goals dsimp [x,layout,FlowLive.Layout.pool,FlowLive.Layout.top]; omega
  obtain ⟨N,done⟩ := FlowLive.execute space hv he cap linked.words hk linked.rows initial out
  refine ⟨N,done.words,(FlowSetup.holds_iff N fb he z.flow).mpr done.live.flow,?_,?_,P,linked,done⟩
  · intro v
    have marks : FlowLive.Marked x N z.parent := done.live.phase
    have zero : N (par+key v) = 0 ↔ z.parent v = none := space.parent_zero (marks v)
    rw [Nat.pos_iff_ne_zero,Option.isSome_iff_ne_none]
    exact not_iff_not.mpr zero
  intro u hu
  refine (done.live.frame u ?_).trans (linked.frame u (by omega))
  change u < fb ∨ (fb+L.length ≤ u ∧ u < par) ∨
    (par+q ≤ u ∧ u < b+q+12*L.length) ∨ b+q+12*L.length+vs.length ≤ u
  omega

end DFVS.Flat.FlowCall
