import SccRows

/-!
# Adjacency tables for residual arcs, including repetitions

The diagonal and arc arrays may start at any one base address. They
are contiguous, so the same program counter and registers pass from
the head initialization loop to the edge loop.
-/
namespace DFVS.Flat.ResidualRows
open Cslib.WordRAM
open Slots (Words WritesIn Keep)
open Induce (Mem)
open SccBase (Row)
open SccRows
open private clear scan moveRow from SccRows

variable {V : Type} {vs : List V} {es : List (V × V)} {key : V → ℕ}
  {q i b w : ℕ} {M N : Mem}

def entry (M : Mem) (vs : List V) (es : List (V × V)) (q b i : ℕ) : Bank :=
  let e := i+2*vs.length
  ⟨M,i,e,e+2*es.length,b,b+q,b+2*q,b+4*q,0,0,0,0⟩

def cost (vs : List V) (es : List (V × V)) := 9*vs.length+20*es.length+3

theorem cost_le (vs : List V) (es : List (V × V)) :
    cost vs es ≤ 64*(vs.length+es.length+1) := by
  unfold cost
  omega

theorem bounded {y : State 13} {t : ℕ} (hb : 0 < b) (hm : Words w M) (hf : Fits w (b+6*q))
    (hlo : i+2*vs.length+2*es.length ≤ b)
    (run : Runs w program ⟨0,(entry M vs es q b i).data⟩ y t) :
    y.data.Bounded w := by
  apply run.bounded
  refine ⟨?_,hm⟩
  intro j
  fin_cases j <;> apply hf.of_le <;> simp [entry,Bank.data] <;> omega

variable [DecidableEq V]

def tables (es : List (V × V)) : RamScc.Tables V :=
  es.foldl (fun t e => RamScc.emit t e.1 e.2) (RamScc.empty V)

structure Built (w q b i : ℕ) (M N : Mem) (key : V → ℕ) (vs : List V)
    (es : List (V × V)) : Prop where
  pos : 0 < b
  frame : WritesIn M N b (b+6*q)
  words : Words w N
  forward : ∀ u, Row N key b (b+6*q) (N (b+key u)) ((tables es).fwd u)
  reverse : ∀ u, Row N key b (b+6*q) (N (b+q+key u)) ((tables es).rev u)
  pools : Rows N key b q (b+2*q+2*es.length) (b+4*q+2*es.length) (tables es)
  trace : ∃ y, Run w 0 (entry M vs es q b i) 29 y (9*vs.length+20*es.length+2) ∧
    y.mem = N ∧ y.f = b+2*q+2*es.length ∧ y.r = b+4*q+2*es.length
  halt : run w program (cost vs es) ⟨0,(entry M vs es q b i).data⟩ = some (1,cost vs es)

theorem execute (hv : RamFlow.Enum vs) (hn : Keys.Names key q)
    (hvol : vs.length+es.length+1 ≤ q) (hm : Words w M)
    (hb : 0 < b) (hf : Fits w (b+6*q)) (hlo : i+2*vs.length+2*es.length ≤ b)
    (hg : Block.HoldsList i (Induce.words key (Induce.diag vs) ++ Induce.words key es) M) :
    ∃ N, Built w q b i M N key vs es := by
  let e := i+2*vs.length
  let z := e+2*es.length
  have he : e ≤ b := by unfold e; omega
  obtain ⟨diagonal,pairs⟩ := Block.holdsList_append_iff.mp hg
  rw [Induce.length_words] at pairs
  simp only [Induce.diag,List.length_map] at pairs
  obtain ⟨A,s,t,start,fr,_,heads⟩ := clear (z := z) (f := b+2*q) (r := b+4*q)
    (u := 0) (v := 0) (a := 0) (x := 0) vs hn (i := i) (e := e)
    rfl he hf diagonal
  have init : Rows A key b q (b+2*q) (b+4*q) (RamScc.empty V) :=
    ⟨fun u => (heads u (hv.all u)).1,fun u => (heads u (hv.all u)).2⟩
  have arcs : Block.HoldsList e (Induce.words key es) A := by
    refine Block.HoldsList.frame pairs (fun j _ hj => fr j (.inl ?_))
    rw [Induce.length_words] at hj
    exact lt_of_lt_of_le hj hlo
  obtain ⟨N,k,m,g,y,go,frame,out⟩ := scan (e := e) (z := z) (u := s)
    (v := 0) (a := t) (x := 0) es hn (i := e) rfl hlo hf
    le_rfl (by omega) le_rfl (by omega) init arcs
  let exit : Bank := ⟨N,z,e,z,b,b+q,b+2*q+2*es.length,b+4*q+2*es.length,k,m,g,y⟩
  have all : Run w 0 (entry M vs es q b i) 29 exit (9*vs.length+20*es.length+2) := by
    rw [show 9*vs.length+20*es.length+2 = (9*vs.length+1)+(20*es.length+1) by omega]
    exact start.trans go
  have stop : step w program ⟨29,exit.data⟩ = .halt 1 :=
    step_halt (s := ⟨29,exit.data⟩) (i := 1) rfl
  refine ⟨N,⟨hb,(fr.widen le_rfl (by omega)).trans frame,
    (bounded hb hm hf hlo all).2,?_,?_,out,⟨exit,all,rfl,rfl,rfl⟩,
    (Executes.of_runs all (Executes.halt stop)).run_eq⟩⟩
  · intro u
    exact moveRow (out.fwd u) (by omega) (by omega) (Keep.refl _ _ _)
  · intro u
    exact moveRow (out.rev u) (by omega) (by omega) (Keep.refl _ _ _)

end DFVS.Flat.ResidualRows
