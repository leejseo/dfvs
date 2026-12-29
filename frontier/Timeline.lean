import Restoration
import SplitStart

/-!
# A common data memory for the recursive trace

Each invocation of a fixed program gets its entry registers. The pivot
and positive-return rounds of a split and the guarded disjoint searches made
during restoration retain indexed semantics. Their output bits are written at the live
keys. There is no intervening replacement of the graph memory.
-/
namespace DFVS.Flat.Slots
open Cslib.WordRAM Induce Indexed.RecControl

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {p : Indexed.Division V}
  {q j k : ℕ} {M N P : Mem}

def plans (q : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V) (p : Indexed.Division V) :=
  put (put (put M 0 q key d p.A) q q key d p.B) (2*q) q key d p.S

theorem plans_spec (hm : Words (width q) M) (hd : d.Valid) (hn : Keys.Names key q)
    (hg : GraphAt M key d (8*q)) (p : Indexed.Division V) :
    let N := plans q M key d p
    Store.Parent N q key d p ∧ WritesIn M N 0 (3*q) ∧ Words (width q) N := by
  have ho : Fits (width q) 1 := by
    unfold Fits width
    have h := Nat.two_pow_pos (2*q.log2+7)
    rw [show 2*q.log2+8 = (2*q.log2+7)+1 by omega, pow_succ]; omega
  obtain ⟨a,h₁,w₁⟩ := put_spec hm ho hd hn 0 p.A
  obtain ⟨b,h₂,w₂⟩ := put_spec w₁ ho hd hn q p.B
  obtain ⟨s,h₃,w₃⟩ := put_spec w₂ ho hd hn (2*q) p.S
  have hf : WritesIn M (plans q M key d p) 0 (3*q) := by
    intro z hz
    exact (h₃ z (by omega)).trans ((h₂ z (by omega)).trans (h₁ z (by omega)))
  refine ⟨⟨⟨fun v => by have := hn.lt v; omega,?_⟩,
    ⟨fun v => by have := hn.lt v; omega,?_⟩,
    ⟨fun v => by have := hn.lt v; omega,s⟩,?_⟩,hf,w₃⟩
  · exact a.frame hn.lt fun z l r => (h₃ z (by omega)).trans (h₂ z (by omega))
  · exact b.frame hn.lt (h₃.keep (by omega))
  · exact Block.HoldsList.frame hg (hf.keep (by omega))

section
variable [Fintype V] [DecidableEq V]

def afterSplit (q : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V) (k : ℕ) :=
  match (d.pivot Indexed.zero).val with
  | none => M
  | some v => if k = 0 then M else
    plans q M key d (d.rounds v k (k+1) (Indexed.single v)
      (Indexed.diff Indexed.one (Indexed.single v))).val

theorem launch (hm : Words (width q) M) (hd : d.Valid) (hn : Keys.Names key q)
    (hg : GraphAt M key d (8*q)) (hv : d.vol ≤ q) (hk : k ≤ q) :
    ∃ T, SplitStart.Produces (width q) M T key d q k ∧
      let N := afterSplit q T key d k
      Words (width q) N ∧ WritesIn M N 0 (3*q) ∧
      ∀ p, (d.split k).val = some p → Store.Parent N q key d p := by
  have hw : Store.width q ≤ width q := by unfold Store.width width; omega
  obtain ⟨T,hT⟩ := SplitStart.setup_at hd hn.inj hn.lt hv le_rfl hk hg hw
  have ht : Words (width q) T := hT.bounded hn.lt hv le_rfl hk hw hm
  have hf : WritesIn M T 0 (3*q) := fun z l => hT.frame z (by omega)
  refine ⟨T,hT,?_⟩
  have hr := hT.ready
  rw [← SplitStart.agreement hd k]
  unfold afterSplit SplitStart.answer
  unfold SplitStart.Ready at hr
  cases he : (d.pivot Indexed.zero).val with
  | none =>
    rw [he] at hr
    exact ⟨ht,hf,fun _ eq => Option.some.inj eq ▸ hr⟩
  | some v =>
    by_cases hz : k = 0
    · simp only [hz,↓reduceIte]
      exact ⟨ht,hf,by simp⟩
    simp only [hz,↓reduceIte]
    obtain ⟨hp,hf',hw'⟩ := plans_spec ht hd hn hT.graph
      (d.rounds v k (k+1) (Indexed.single v) (Indexed.diff Indexed.one (Indexed.single v))).val
    exact ⟨hw',hf.trans hf',fun _ eq => Option.some.inj eq ▸ hp⟩

end

/-- Program calls on a shared data memory, labelled by the control events
at which they occur. The last index is a bound including indexed work. -/
inductive Path (q : ℕ) : Mem → Mem → List Tag → ℕ → Prop where
  | move {M N : Mem} {c : ℕ} (h : Moves (width q) M N c) : Path q M N [] c
  | leaf (M : Mem) : Path q M M [.leaf] 0
  | right (M : Mem) : Path q M M [.right] 0
  | halt (M : Mem) : Path q M M [.halt] 0
  | plan {V : Type} [Fintype V] [DecidableEq V] {M T : Mem} {key : V → ℕ}
      {d : Indexed.Data V} {k : ℕ} (h : SplitStart.Produces (width q) M T key d q k) :
      Path q M (afterSplit q T key d k)
        [if (d.split k).val.isSome then .fork else .leaf] (SplitStart.charge d k)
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
      (hR : Restoration.Execution q N P key d (Merge.W d p l r) k) :
      Path q M P [.join] (24*d.vs.length+4+Restoration.charge d (Merge.W d p l r) k)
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
