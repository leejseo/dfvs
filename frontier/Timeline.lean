import Budgets
import RegionRounds

/-!
# A common data memory for the recursive trace

The caller prepares the entry registers of each fixed program. The root-pair
and region computations and the guarded disjoint searches retain indexed
semantics. The store loop writes their returned masks at live keys. There is no intervening replacement of the graph memory.
-/
namespace DFVS.Flat.Slots
open Cslib.WordRAM Induce Indexed.RecControl

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {p : Indexed.Division V}
  {q j k : ℕ} {M N P : Mem}

def plans (q : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V) (p : Indexed.Division V) :=
  put (put (put M 0 q key d p.A) q q key d p.B) (2*q) q key d p.S

def Published (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (p : Indexed.Division V) : Prop :=
  ∃ U T, Publish.Written q M U key d p.A 0 ∧ Publish.Written q U T key d p.B q ∧
    Publish.Written q T N key d p.S (2*q)

theorem plans_spec (hm : Words (width q) M) (hd : d.Valid) (hn : Keys.Names key q)
    (hg : GraphAt M key d (8*q)) (hv : d.vol ≤ q) (p : Indexed.Division V) :
    let N := plans q M key d p
    Store.Parent N q key d p ∧ WritesIn M N 0 (3*q) ∧ Words (width q) N ∧
      Published q M N key d p := by
  have A := Publish.execute (g := 0) hm hd hn hv hg.diagonal (by omega) p.A
  have B := Publish.execute (g := q) A.words hd hn hv
    (hg.diagonal.frame (fun z l _ => A.frame z (.inr (by omega)))) (by omega) p.B
  have S := Publish.execute (g := 2*q) B.words hd hn hv
    (hg.diagonal.frame (fun z l _ => (B.frame z (.inr (by omega))).trans
      (A.frame z (.inr (by omega))))) (by omega) p.S
  have h₁ := A.frame
  have h₂ := B.frame
  have h₃ := S.frame
  have hf : WritesIn M (plans q M key d p) 0 (3*q) := by
    intro z hz
    exact (h₃ z (by omega)).trans ((h₂ z (by omega)).trans (h₁ z (by omega)))
  refine ⟨⟨⟨fun v => by have := hn.lt v; omega,?_⟩,
    ⟨fun v => by have := hn.lt v; omega,?_⟩,
    ⟨fun v => by have := hn.lt v; omega,S.result⟩,?_⟩,hf,S.words,_,_,A,B,S⟩
  · exact A.result.frame hn.lt fun z l r => (h₃ z (by omega)).trans (h₂ z (by omega))
  · exact B.result.frame hn.lt (h₃.keep (by omega))
  · exact Block.HoldsList.frame hg (hf.keep (by omega))

section
variable [Fintype V] [DecidableEq V]

def afterSplit (q : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V) (k : ℕ) :=
  match (d.pivot Indexed.zero).val with
  | none => M
  | some v => if k = 0 then M else
    plans q M key d (d.rounds v k (k+1) (Indexed.single v)
      (Indexed.diff Indexed.one (Indexed.single v))).val

def Outputs (q : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V) (k : ℕ) : Prop :=
  match (d.pivot Indexed.zero).val with
  | none => True
  | some v => if k = 0 then True else
    let p := (d.rounds v k (k+1) (Indexed.single v)
      (Indexed.diff Indexed.one (Indexed.single v))).val
    Published q M (plans q M key d p) key d p

theorem launch (hm : Words (width q) M) (hd : d.Valid) (hn : Keys.Names key q)
    (hg : GraphAt M key d (8*q)) (hv : d.vol ≤ q) (hk : k ≤ q) :
    ∃ T, RegionRounds.Started q M T key d k ∧
      let N := afterSplit q T key d k
      Words (width q) N ∧ Keep M N (stride q) (42*(q*q)) ∧
      Outputs q T key d k ∧ ∀ p, (d.split k).val = some p → Store.Parent N q key d p := by
  obtain ⟨T,hT⟩ := RegionRounds.execute hm hd hn hg hv hk
  have ht := hT.words
  have hf := hT.keep
  refine ⟨T,hT,?_⟩
  rw [← SplitStart.agreement hd k]
  unfold afterSplit Outputs SplitStart.answer
  cases he : (d.pivot Indexed.zero).val with
  | none =>
    have hr := hT.dag he
    exact ⟨ht,hf,trivial,fun _ eq => Option.some.inj eq ▸ hr⟩
  | some v =>
    by_cases hz : k = 0
    · simp only [hz,↓reduceIte]
      exact ⟨ht,hf,trivial,by simp⟩
    simp only [hz,↓reduceIte]
    obtain ⟨hp,hf',hw',publish⟩ := plans_spec ht hd hn hT.graph hv
      (d.rounds v k (k+1) (Indexed.single v) (Indexed.diff Indexed.one (Indexed.single v))).val
    exact ⟨hw',hf.trans (hf'.keep (.inr (by unfold stride; omega))),publish,fun _ eq => Option.some.inj eq ▸ hp⟩

end

/-- Program calls on a shared data memory, labelled by the control events
at which they occur. The last index is a bound including indexed work. -/
inductive Path (q : ℕ) : Mem → Mem → List Tag → ℕ → Prop where
  | move {M N : Mem} {c : ℕ} (h : Moves (width q) M N c) : Path q M N [] c
  | leaf (M : Mem) : Path q M M [.leaf] 0
  | right (M : Mem) : Path q M M [.right] 0
  | halt (M : Mem) : Path q M M [.halt] 0
  | plan {V : Type} [Fintype V] [DecidableEq V] {M T : Mem} {key : V → ℕ}
      {d : Indexed.Data V} {k : ℕ} (h : RegionRounds.Started q M T key d k)
      (out : Outputs q T key d k) :
      Path q M (afterSplit q T key d k)
        [if (d.split k).val.isSome then .fork else .leaf] (RegionRounds.charge d k)
  | children {V : Type} [Fintype V] {M T N : Mem}
      {key : V → ℕ} {d : Indexed.Data V} {p : Indexed.Division V}
      (a : Produces (width q) M T key d p.A (8*q) (8*q+(pack key d).length) 0)
      (b : Produces (width q) T N key d p.B (8*q)
        (8*q+(pack key d).length+(result key d p.A).length) q) :
      Path q M N [] (32*d.vol)
  | reject {V : Type} {M : Mem} {d : Indexed.Data V} {l r : Bool} {s : ℕ}
      (h : Merge.Run (width q) 0 (Merge.entry M d q (8*q) l r)
        27 (Merge.entry M d q (8*q) l r) s)
      (hc : s+1 ≤ 3) : Path q M M [.join] 3
  | join {V : Type} [Fintype V] [DecidableEq V]
      {M N : Mem} {key : V → ℕ} {d : Indexed.Data V} {p : Indexed.Division V}
      {l : Indexed.Mask ↥(Indexed.read p.A)} {r : Indexed.Mask ↥(Indexed.read p.B)}
      {P : Mem} (k : ℕ) (h : Merge.Merged (width q) M N key d p l r q (8*q))
      (hR : Budgets.Execution q N P key d (Merge.W d p l r) k) :
      Path q M P [.join] (24*d.vs.length+4+Budgets.charge d (Merge.W d p l r) k)
  | seq {M N P : Mem} {A B : List Tag} {a b : ℕ}
      (x : Path q M N A a) (y : Path q N P B b) : Path q M P (A++B) (a+b)
  | mono {M N : Mem} {A : List Tag} {a b : ℕ} (x : Path q M N A a)
      (h : a ≤ b) : Path q M N A b

def Target (q i : ℕ) (key : V → ℕ) (t : Indexed.RecControl.Task V) (M : Mem) : Prop :=
  ∃ N, Path q M N (tree t).events (64*t.search.time) ∧ Words (width q) N ∧
    Keep M N (stride q) i ∧ Reply N key t.search.val (7*q)

def Works (q i : ℕ) (key : V → ℕ) (t : Indexed.RecControl.Task V) : Prop :=
  ∀ M, Words (width q) M → GraphAt M key t.d (8*q) → Target q i key t M

end DFVS.Flat.Slots
