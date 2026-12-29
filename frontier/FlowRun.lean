import FlowScan
import FlowPath
import FlowSetup

/-!
# Executing a capped search from the initialized row array

The five scratch registers carry over from each segment to the next.
The program does not read the deadline.
-/
namespace DFVS.Flat.FlowLive
open Cslib.WordRAM (Fits Runs)
open RamFlow FlowStep
open Induce (Mem)
open Slots (Words)
open FlowSetup (ready ticks)

variable {V E : Type} {x : Layout V E} {M N : Mem} {k p : ℕ} {s : State V E}
  {start : E → ℕ} {z : Banks V E} {ok : Bool}

def config (x : Layout V E) (M : Mem) (s : State V E) :=
  atPC (pc s.2.1) (bank x M s)

variable [Fintype V] [DecidableEq V] [DecidableEq E]

theorem simulate (a : Space x) (start : E → ℕ) (h : Live x M s)
    (hs : Safe x.g x.vs.length x.L.length p s)
    (hs' : Safe x.g x.vs.length x.L.length p (step x.g x.vs x.L start s))
    (hm : Words x.w M) (hk : Fits x.w s.1) :
    Sim x M s (step x.g x.vs x.L start s) := by
  obtain ⟨k,c,z⟩ := s
  cases c with
  | wipe | load => exact False.elim h.phase
  | clear => exact clearSim a start h hs hs'
  | scan => exact scanSim a start h hs hs' hk
  | back => exact backSim a start h hs hs'
  | send => exact sendSim a start h hs hs' hm
  | halt ok => exact ⟨M,idle x.w _ ok,h⟩

theorem iterate (a : Space x) (hv : Enum x.vs) (hc : ∀ e, start e ≤ x.g.cap e)
    (h : Live x M s) (hs : Safe x.g x.vs.length x.L.length p s)
    (t r l y u j : ℕ) (hb : (config x M s r l y u j).data.Bounded x.w) :
    let e := (step x.g x.vs x.L start)^[t] s
    ∃ N r' l' y' u' j' n, n ≤ 30*t ∧ Runs x.w FlowStep.program
      (config x M s r l y u j) (config x N e r' l' y' u' j') n ∧ Live x N e := by
  induction t generalizing s M r l y u j with
  | zero => exact ⟨M,r,l,y,u,j,0,le_rfl,.refl _,h⟩
  | succ t ih =>
    have hs' := hs.step hv x.L start hc
    obtain ⟨B,tick,b⟩ := simulate a start h hs hs' hb.2 (hb.1 15)
    obtain ⟨r₁,l₁,y₁,u₁,j₁,n,hn,go⟩ := tick r l y u j
    obtain ⟨N,r₂,l₂,y₂,u₂,j₂,m,hm,rest,last⟩ :=
      ih b hs' r₁ l₁ y₁ u₁ j₁ (go.bounded hb)
    rw [Function.iterate_succ_apply]
    exact ⟨N,r₂,l₂,y₂,u₂,j₂,n+m,by omega,go.trans rest,last⟩

omit [Fintype V] [DecidableEq E] in
theorem beginRun (a : Space x) (hv : Enum x.vs) (hm : Words x.w x.old) (hk : Fits x.w p)
    (rows : ∀ v, x.row (x.old (x.head+x.key v)) (FlowData.rows x.g x.L v))
    (flow : ∀ e, x.old (x.addr e) = start e) :
    let s := ready x.g x.vs x.L start p
    Live x x.old s ∧ (config x x.old s 0 0 0 0 0).data.Bounded x.w := by
  have := a.limits
  have src := a.names.lt x.g.src
  have dst := a.names.lt x.g.dst
  have eq : x.stop-2*x.vs.length = x.i := by unfold Layout.stop; omega
  refine ⟨⟨Frame.refl x x.old,rows,flow,?_,fun v ne => False.elim (ne (hv.all v))⟩,?_⟩
  · rw [eq]
    exact a.nodes
  · refine Bank.bounded hm (a.fit.of_le a.five) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hk ?_
    all_goals
      apply a.fit.of_le
      simp only [bank,ready,depth,vertex,cursor,eq,Nat.add_zero]
      have : x.i ≤ x.stop := Nat.le_add_right ..
      omega

def entry (x : Layout V E) (start : E → ℕ) (p : ℕ) :=
  config x x.old (ready x.g x.vs x.L start p) 0 0 0 0 0

def cost (vs : List V) (L : List E) (p : ℕ) := 30*ticks vs L p+1

structure Done (x : Layout V E) (start : E → ℕ) (p : ℕ) (N : Mem)
    (k : ℕ) (ok : Bool) (z : Banks V E) : Prop where
  words : Words x.w N
  live : Live x N (k,.halt ok,z)
  initial : (entry x start p).data.Bounded x.w
  trace : ∃ y t, t+1 ≤ cost x.vs x.L p ∧
    Runs x.w program (entry x start p) y t ∧ y.data.mem = N ∧
    Cslib.WordRAM.step x.w program y = .halt ok.toNat

theorem execute (a : Space x) (hv : Enum x.vs) (he : Enum x.L)
    (hc : ∀ e, start e ≤ x.g.cap e) (hm : Words x.w x.old) (hk : Fits x.w p)
    (rows : ∀ v, x.row (x.old (x.head+x.key v)) (FlowData.rows x.g x.L v))
    (flow : ∀ e, x.old (x.addr e) = start e)
    (out : run x.g x.vs x.L start p blank = (k,.halt ok,z)) :
    ∃ N, Done x start p N k ok z := by
  obtain ⟨h,hb⟩ := beginRun a hv hm hk rows flow
  have hs := FlowSetup.safe x.g hv he start p hc
  have go := iterate a hv hc h hs (ticks x.vs x.L p) 0 0 0 0 0 hb
  rw [FlowSetup.run_eq x.g hv he] at out
  dsimp only at go
  rw [out] at go
  obtain ⟨N,r,l,y,u,j,n,hn,tr,last⟩ := go
  refine ⟨N,(tr.bounded hb).2,last,hb,_,n,by unfold cost; omega,tr,rfl,?_⟩
  exact halt x.w _ ok r l y u j

end DFVS.Flat.FlowLive
