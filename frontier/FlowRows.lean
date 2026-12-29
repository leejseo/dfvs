import FlowLink
import FlowData
import SccReset

/-!
# Linked flow adjacency lists in the wire enumeration order

Clear the heads using the live node records. Each wire then contributes
a forward and a backward dart. The flow cursor is incremented only after
both cells have been written. The flow words themselves are untouched.
-/
namespace DFVS.Flat
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words WritesIn Keep)
open RamFlow (Dart origin target)

variable {V E : Type} {key : V → ℕ} {addr : E → ℕ} {g : Flow.Network V E}
  {M N : Mem} {w b q i p lo hi l h : ℕ}

namespace FlowData

theorem Cell.move {d : Dart E} (c : Cell M key addr g lo hi p d)
    (hl : l ≤ lo) (hh : hi ≤ h) (hk : Keep M N lo hi) : Cell N key addr g l h p d := by
  obtain ⟨a,z,v,f,k,t,u⟩ := c
  refine ⟨hl.trans a,z.trans hh,?_,?_,?_,?_,?_⟩
  all_goals rw [hk _ (by omega) (by omega)]; assumption

theorem Row.move {ds : List (Dart E)} (r : Row M key addr g lo hi p ds)
    (hl : l ≤ lo) (hh : hi ≤ h) (hk : Keep M N lo hi) : Row N key addr g l h p ds := by
  induction ds generalizing p with
  | nil => exact r
  | cons d ds ih =>
    rw [Row] at r ⊢
    obtain ⟨c,tail⟩ := r
    have a := c.1
    have z := c.2.1
    rw [hk (p+1) (by omega) (by omega)]
    exact ⟨c.move hl hh hk,ih tail⟩

end FlowData

namespace FlowRows
open FlowData (Cell Row wire rows)
open FlowLink (push insert Bank Run)
open private scan from SccReset

variable {vs : List V} {L : List E} {c e f fb : ℕ}
  [DecidableEq V]

private theorem extend (hn : Keys.Names key q) (hl : b+q ≤ p)
    {A : RamFlow.Rows V E}
    (hA : ∀ v, Row M key addr g (b+q) p (M (b+key v)) (A v))
    (d : Dart E) (hf : addr d.2 = f) :
    let T := push M b p f (key (origin g d)) (key (target g d)) (g.cap d.2) d.1.toNat
    (∀ v, Row T key addr g (b+q) (p+6) (T (b+key v)) (RamFlow.prepend g A d v)) ∧
      WritesIn M T b (p+6) := by
  intro T
  have hs := hn.lt (origin g d)
  have old (v : V) : Row T key addr g (b+q) (p+6) (M (b+key v)) (A v) :=
    (hA v).move le_rfl (by omega)
      (fun z l h => FlowLink.away (by omega) (.inl h))
  refine ⟨?_,FlowLink.frame (by omega)⟩
  intro v
  unfold RamFlow.prepend
  by_cases he : v = origin g d
  · subst v
    obtain ⟨head,tar,nxt,loc,cap,dir,src⟩ :=
      FlowLink.fields (d := d.1.toNat) M (key (target g d)) f (g.cap d.2)
        (by omega : b+key (origin g d) < p)
    unfold T
    rw [Function.update_self,head,Row,nxt]
    exact ⟨⟨hl,le_rfl,tar,loc.trans hf.symm,cap,dir,src⟩,old _⟩
  have hne : key v ≠ key (origin g d) := fun h => he (hn.inj h)
  have hv := hn.lt v
  have eq : T (b+key v) = M (b+key v) := FlowLink.away (by omega) (.inl (by omega))
  rw [Function.update_of_ne he,eq]
  exact old _

private theorem extendPair (hn : Keys.Names key q) (hl : b+q ≤ p)
    {A : RamFlow.Rows V E}
    (hA : ∀ v, Row M key addr g (b+q) p (M (b+key v)) (A v)) (z : E) (hf : addr z = f) :
    let T := insert M b p f (key (g.tail z)) (key (g.head z)) (g.cap z)
    (∀ v, Row T key addr g (b+q) (p+12) (T (b+key v)) (RamFlow.loadWire g A z v)) ∧
      WritesIn M T b (p+12) := by
  obtain ⟨a,ha⟩ := extend hn hl hA (true,z) hf
  obtain ⟨d,hd⟩ := extend hn (by omega : b+q ≤ p+6) a (false,z) hf
  exact ⟨d,(ha.widen le_rfl (by omega)).trans hd⟩

variable [DecidableEq E]

private theorem buildRows (hn : Keys.Names key q) (L : List E) (r : Bank)
    (hL : L.Nodup) (ha : ∀ z ∈ L, addr z = r.f+L.idxOf z)
    (hc : Block.HoldsList r.i (L.flatMap (NetLayout.record key g)) r.mem)
    (he : r.i+3*L.length = r.e) (ls : r.e ≤ r.b) (lf : r.f+L.length ≤ r.b)
    (hl : r.b+q ≤ r.p) (hw : Fits w (r.p+12*L.length))
    (A : RamFlow.Rows V E)
    (hA : ∀ v, Row r.mem key addr g (r.b+q) r.p (r.mem (r.b+key v)) (A v)) :
    ∃ s, Run w 0 r 39 s (39*L.length+1) ∧ s.p = r.p+12*L.length ∧
      WritesIn r.mem s.mem r.b (r.p+12*L.length) ∧
      ∀ v, Row s.mem key addr g (r.b+q) (r.p+12*L.length) (s.mem (r.b+key v))
        ((L.foldl (RamFlow.loadWire g) A) v) := by
  induction L generalizing A r with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.foldl_nil] at he ⊢
    refine ⟨r,.single ?_,rfl,fun _ _ => rfl,hA⟩
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 39) rfl,
      if_pos (show (Cond.eq 2 3).Holds r.data from he)]
  | cons z L ih =>
    rw [List.length_cons,Nat.mul_succ] at he hw
    rw [List.length_cons] at lf
    obtain ⟨hz,hL'⟩ := List.nodup_cons.mp hL
    obtain ⟨hu,hv,hk,tail⟩ :=
      (Block.holdsList_cons_iff.mp hc).imp_right fun hh =>
        (Block.holdsList_cons_iff.mp hh).imp_right Block.holdsList_cons_iff.mp
    change Block.HoldsList (r.i+3) (L.flatMap (NetLayout.record key g)) r.mem at tail
    have h₁ := hn.lt (g.tail z)
    have h₂ := hn.lt (g.head z)
    have h₃ : addr z = r.f := by simpa using ha z (.head _)
    obtain ⟨next,fr⟩ := extendPair hn hl hA z h₃
    have first := FlowLink.wire (i := r.i) (e := r.e) (b := r.b) (p := r.p)
      (f := r.f) (by omega) (hw.of_le (by omega)) hu hv hk
      (hw.of_le (by omega)) (hw.of_le (by omega)) (hw.of_le (by omega))
      (hw.of_le (by omega)) r.u r.v r.k r.h r.x
    let T : Bank := ⟨insert r.mem r.b r.p r.f (key (g.tail z)) (key (g.head z)) (g.cap z),
      r.i+3,r.e,r.b,r.p+12,r.f+1,key (g.tail z),key (g.head z),g.cap z,r.b+key (g.head z),
      push r.mem r.b r.p r.f (key (g.tail z)) (key (g.head z)) (g.cap z) 1 (r.b+key (g.head z))⟩
    have ht : Block.HoldsList T.i (L.flatMap (NetLayout.record key g)) T.mem := by
      apply Block.HoldsList.frame tail
      intro a _ h
      rw [NetLayout.length] at h
      exact fr _ (.inl (by omega))
    have ha' : ∀ y ∈ L, addr y = T.f+L.idxOf y := by
      intro y hy
      have ne : z ≠ y := by rintro rfl; exact hz hy
      rw [ha y (.tail _ hy),List.idxOf_cons_ne _ ne]
      dsimp [T]
      omega
    obtain ⟨s,go,out,bound,done⟩ := ih T hL' ha' ht (by dsimp [T]; omega) ls
      (by dsimp [T]; omega) (by dsimp [T]; omega) (hw.of_le (by dsimp [T]; omega)) _ next
    rw [List.length_cons,show 39*(L.length+1)+1 = 39+(39*L.length+1) by omega,
      show r.p+12*(L.length+1) = r.p+12+12*L.length by omega]
    exact ⟨s,first.trans go,out,(fr.widen le_rfl (by omega)).trans bound,done⟩

def clearEntry (M : Mem) (i b : ℕ) (vs : List V) : State 6 :=
  ⟨0,SccReset.regs M i (i+2*vs.length) b 0⟩

def entry (M : Mem) (c fb b q : ℕ) (L : List E) : Bank :=
  ⟨M,c,c+3*L.length,b,b+q,fb,0,0,0,0,0⟩

def clearCost (vs : List V) := 6*vs.length+2
def linkCost (L : List E) := 39*L.length+2
def cost (vs : List V) (L : List E) := clearCost vs+linkCost L

omit [DecidableEq V] [DecidableEq E] in
theorem cost_le (vs : List V) (L : List E) :
    cost vs L ≤ 10*vs.length+48*L.length+6 := by
  unfold cost clearCost linkCost
  omega

structure Built (w q b i c fb : ℕ) (M N : Mem) (key : V → ℕ)
    (g : Flow.Network V E) (vs : List V) (L : List E) : Prop where
  words : Words w N
  frame : WritesIn M N b (b+q+12*L.length)
  rows : ∀ v, Row N key (wire fb L) g (b+q) (b+q+12*L.length) (N (b+key v))
    (FlowData.rows g L v)
  trace : ∃ P y s,
    (clearEntry M i b vs).data.Bounded w ∧
    Runs w SccReset.program (clearEntry M i b vs)
      ⟨6,SccReset.regs P (i+2*vs.length) (i+2*vs.length) b y⟩ (6*vs.length+1) ∧
    (∀ v, P (b+key v) = 0) ∧ WritesIn M P b (b+q) ∧
    (entry P c fb b q L).data.Bounded w ∧
    Run w 0 (entry P c fb b q L) 39 s (39*L.length+1) ∧
    s.mem = N ∧ s.p = b+q+12*L.length

theorem Built.halt (h : Built w q b i c fb M N key g vs L) :
    ∃ P, run w SccReset.program (clearCost vs) (clearEntry M i b vs) = some (0,clearCost vs) ∧
      run w FlowLink.program (linkCost L) ⟨0,(entry P c fb b q L).data⟩ =
        some (b+q+12*L.length,linkCost L) := by
  obtain ⟨P,y,s,_,wipe,_,_,_,go,_,eq⟩ := h.trace
  have h₁ : step w SccReset.program
      ⟨6,SccReset.regs P (i+2*vs.length) (i+2*vs.length) b y⟩ = .halt 0 :=
    step_halt (s := ⟨6,SccReset.regs P (i+2*vs.length) (i+2*vs.length) b y⟩) (i := 0) rfl
  have h₂ : step w FlowLink.program ⟨39,s.data⟩ = .halt s.p :=
    step_halt (s := ⟨39,s.data⟩) (i := 5) rfl
  rw [eq] at h₂
  exact ⟨P,(Executes.of_runs wipe (Executes.halt h₁)).run_eq,
    (Executes.of_runs go (Executes.halt h₂)).run_eq⟩

theorem execute (hn : Keys.Names key q) (hv : RamFlow.Enum vs) (he : RamFlow.Enum L)
    (hm : Words w M) (hg : Block.HoldsList i (Induce.words key (Induce.diag vs)) M)
    (hr : Block.HoldsList c (L.flatMap (NetLayout.record key g)) M)
    (hi : i+2*vs.length ≤ b) (hc : c+3*L.length ≤ b) (hf : fb+L.length ≤ b)
    (hb : 2 ≤ b) (hw : Fits w (b+q+12*L.length)) :
    ∃ N, Built w q b i c fb M N key g vs L := by
  have init : (clearEntry M i b vs).data.Bounded w := by
    refine ⟨?_,hm⟩
    intro z
    fin_cases z <;> apply hw.of_le <;> simp [clearEntry,SccReset.regs] <;> omega
  obtain ⟨P,y,wipe,zero,untouched⟩ :=
    scan (x := 0) vs hn rfl hi (hw.of_le (by omega)) hg
  have fr : WritesIn M P b (b+q) := by
    intro z hz
    exact untouched _ (fun v _ => by have := hn.lt v; omega)
  have recs : Block.HoldsList c (L.flatMap (NetLayout.record key g)) P := by
    apply Block.HoldsList.frame hr
    intro z _ hz
    rw [NetLayout.length] at hz
    exact fr z (.inl (by omega))
  have start : (entry P c fb b q L).data.Bounded w := by
    refine ⟨?_,(wipe.bounded init).2⟩
    intro z
    fin_cases z <;> apply hw.of_le <;> simp [entry,Bank.data] <;> omega
  have hz (v : V) : P (b+key v) = 0 := zero _ (hv.all v)
  obtain ⟨s,run,ptr,out,linked⟩ := buildRows (addr := wire fb L) hn L
    (entry P c fb b q L) he.nodup (fun _ _ => rfl) recs rfl hc hf le_rfl hw
    (fun _ => []) hz
  exact ⟨s.mem,(run.bounded start).2,(fr.widen le_rfl (by omega)).trans out,
    linked,P,y,s,init,wipe,hz,fr,start,run,rfl,ptr⟩

end FlowRows
end DFVS.Flat
