import CutLoad
import Pool

/-! # A path of physical queries with no network mask streams -/
namespace DFVS.Flat.CutLoad
open Induce (Mem)
open Slots (GraphAt BankAt Keep width Words)
open Indexed (Mask diff zero)
open Pivot (base)
open NetBuild (wireBase)
open CutPath (selected includeSide exclude)
open MaskLoad (Setup)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {M N P : Mem}
    {q p m j : ℕ} {W L C S T U I D A : Mask V}

structure Live (q : ℕ) (M : Mem) (key : V → ℕ) (W S T U : Mask V) : Prop where
  w : BankAt M key W (14*q)
  s : BankAt M key S q
  t : BankAt M key T (2*q)
  u : BankAt M key U (3*q)

theorem Live.frame (s : Live q M key W S T U) (hn : Keys.Names key q) (hq : 0 < q)
    (hi : Keep M N (14*q) (base q)) (lo : Keep M N q (4*q)) : Live q N key W S T U := by
  have := big hq
  exact ⟨s.w.frame hn.lt (hi.sub le_rfl (by omega)),s.s.frame hn.lt (lo.sub le_rfl (by omega)),
    s.t.frame hn.lt (lo.sub (by omega) (by omega)),s.u.frame hn.lt (lo.sub (by omega) (by omega))⟩

variable [DecidableEq V]

theorem Live.through (s : Live q M key W S T U) (hn : Keys.Names key q) (hq : 0 < q)
    (r : CutPath.Inspected q M N key d A D j) : Live q N key W S T U := by
  obtain ⟨H,g,k⟩ := r.trace
  have := big hq
  have low : Keep H N q (4*q) := by
    intro i l u
    rw [k.write]
    cases CutPick.pivot d (d.boundary A).val D with
    | none => rfl
    | some v =>
      have := hn.lt v
      rw [CutPick.put]
      exact Function.update_of_ne (by split <;> omega) _ _
  exact s.frame hn hq ((g.frame.keep (.inl le_rfl)).trans (k.frame.keep (.inr (by omega))))
    ((g.frame.keep (.inl (by omega))).trans low)

variable [Fintype V] {r : Mode}

structure Query (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W S T U : Mask V) (p : ℕ) (I D : Mask V) (r : Mode) : Prop where
  output : Setup q N key d
  live : Live q N key W S T U
  bits : ∀ X, (d.query W S T U p I D).val = some X → BankAt N key X 0
  trace : ∃ H B C X Y k ok z,
    Moves q M H key d W S T U I D r ∧
    NetNodes.Built (width q) q (base q) H B key d ∧
    NetVertex.Written (width q) q (wireBase q) B C key d W S T U p I D ∧
    NetArc.Written (width q) q (wireBase q + 12*d.vs.length) C X key d p ∧
    NetFlow.Forward q X Y key d (d.net W S T U p I D) p k ok z ∧
    ok = (d.query W S T U p I D).val.isSome ∧
    (if ok then ∃ Z, NetFlow.Backward q Y Z key d (d.net W S T U p I D) z.flow ∧
      FarSide.Written q Z N key d else N = Y)

theorem query (s : Setup q M key d) (i : Input q M key W S T U I D r)
    (f : FarSide.Computed q M N key d W S T U p I D) :
    Query q M N key d W S T U p I D r := by
  obtain ⟨P,flow,last⟩ := f.trace
  obtain ⟨X,Y,k,ok,z,built,fwd,bit,rev⟩ := flow.trace
  obtain ⟨H,B,C,a,b,c,e⟩ := built.trace
  obtain ⟨Y₁,zero,first⟩ := fwd.calls
  have hi : Keep H N q (base q) := by
    have pre : Keep H Y q (base q) := by
      unfold wireBase at *
      exact (b.frame.keep (.inl le_rfl)).trans ((c.frame.keep (.inl (by omega))).trans
        ((e.frame.keep (.inl (by omega))).trans
          ((zero.frame.keep (.inl (by omega))).trans (fun i _ hi => first.frame i (.inl (by omega))))))
    have tail : Keep Y P q (base q) := by
      split at rev
      · obtain ⟨Z,r,flag,copy,_,run⟩ := rev
        exact (copy.frame.keep (.inl (by omega))).trans (fun i _ hi => run.frame i (.inl (by omega)))
      · rw [rev]; exact Keep.refl _ _ _
    apply (pre.trans tail).trans
    split at last
    · exact last.frame.keep (.inr (by omega))
    · rw [last]; exact Keep.refl _ _ _
  have w : BankAt M key W (14*q) := by cases i <;> assumption
  have l : Live q H key W S T U :=
    ⟨w.frame s.hn.lt (a.frame.keep (.inr (by omega))),a.s,a.t,a.u⟩
  have := big s.hq
  refine ⟨⟨s.hd,s.hn,s.hv,f.words,f.graph⟩,l.frame s.hn s.hq (hi.sub (by omega) le_rfl)
    (hi.sub le_rfl (by omega)),f.result,H,B,C,X,Y,k,ok,z,moves s a i,b,c,e,fwd,?_,?_⟩
  · rw [FarSide.ok_eq s.hd]; exact bit
  · rw [← bit] at last
    cases ok
    · exact last.trans rev
    · exact ⟨P,rev,last⟩

def Path (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (W S T U : Mask V) (p : ℕ) :
    ℕ → Mask V → Mask V → ℕ → Mem → Mem → Mode → Prop
  | 0, i, b, _, M, N, r => Query q M N key d W S T U p i b r
  | m+1, i, b, j, M, N, r =>
    ∃ P, Query q M P key d W S T U p i b r ∧
      match (d.query W S T U p i b).val with
      | none => N = P
      | some a =>
        ∃ R, CutPath.Inspected q P R key d a b j ∧
          match selected d a b with
          | none => N = R
          | some v => Path q key d W S T U p m (includeSide a j v) (exclude b j v) (j/2) R N .child

theorem path (s : Setup q M key d) (i : Input q M key W S T U I D r)
    (f : CutPath.Trace q key d W S T U p m I D j M N) :
    Path q key d W S T U p m I D j M N r ∧ Live q N key W S T U := by
  induction m generalizing I D j M r with
  | zero =>
    have g := query s i (p := p) f
    exact ⟨g,g.live⟩
  | succ m ih =>
    obtain ⟨P,u,t⟩ := f
    have g := query s i u
    rw [Path]
    cases eq : (d.query W S T U p I D).val with
    | none =>
      rw [eq] at t
      subst N
      exact ⟨⟨P,g,rfl⟩,g.live⟩
    | some a =>
      rw [eq] at t
      obtain ⟨R,b,y⟩ := t
      have z := g.live.through s.hn s.hq b
      cases e : selected d a D with
      | none =>
        rw [e] at y
        subst N
        exact ⟨⟨P,g,R,b,by rw [e]⟩,z⟩
      | some v =>
        rw [e] at y
        obtain ⟨x,w⟩ := b.child v e
        have st : Setup q R key d := ⟨s.hd,s.hn,s.hv,b.words,b.graph⟩
        obtain ⟨next,last⟩ := ih (j := j/2) st (.child z.w z.s z.t z.u x w) y
        exact ⟨⟨P,g,R,b,by rw [e]; exact next⟩,last⟩

end DFVS.Flat.CutLoad
