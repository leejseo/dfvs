import SccStore

/-! # Memory changes for the four cases of the iterative DFS -/
namespace DFVS.Flat.SccStore
open Cslib.WordRAM RamScc SccBase
open Induce (Mem)
open Slots (Keep WritesIn)

variable {V : Type} {key : V → ℕ} {A : V → List V} {M N : Mem}
  {b q h i j r o n w p : ℕ} {L R : List V} {S : List (V × List V)}
  {x y : V} {u : Work V} {c : Config V}

theorem Live.root (a : Live key A b q h r o ⟨u,n,x::L,[]⟩ M)
    (hr : 2*(x::L).length ≤ r) :
    M (r-2*(x::L).length) = key x ∧
    Live key A b q h r o ⟨u,n+1,L,[]⟩ M := by
  have he : r-2*(x::L).length+1+1 = r-2*L.length := by
    simp only [List.length_cons] at *; omega
  have hx := a.roots
  change Block.HoldsList (r-2*(x::L).length) (vector key (x::L)) M at hx
  rw [cons_vec,Block.holdsList_cons_iff,Block.holdsList_cons_iff,he] at hx
  exact ⟨hx.1,a.table,hx.2.2,a.output,a.marks,a.stack,fun _ => Nat.succ_pos _⟩

theorem Live.arc (a : Live key A b q h r o ⟨u,n,L,(x,y::R)::S⟩ M)
    (hs : Space w q b h r o) (hn : Keys.Names key q)
    (hl : L.length ≤ q) (ho : u.out.length ≤ q) (ht : S.length+1 ≤ q) :
    let j := top b q S.length+1
    let p := M j
    let N := Function.update M j (M (p+1))
    b ≤ p ∧ p+2 ≤ tags b q ∧ M p = key y ∧
    WritesIn M N (tags b q) (b+9*q) ∧
    Live key A b q h r o ⟨u,n,L,(x,R)::S⟩ N := by
  intro j p N
  obtain ⟨hx,hr,tail⟩ := (show Frames key b q M ((x,y::R)::S) from a.stack)
  rw [Row] at hr
  obtain ⟨lo,hi,hy,hr⟩ := hr
  have wj : WritesIn M N j (j+1) := update_frame M j _
  have fr := wj.widen (show tags b q ≤ j by unfold j top bottom tags; omega)
    (show j+1 ≤ b+9*q by unfold j top bottom; omega)
  have keep := fr.keep (s := b) (t := tags b q) (.inl le_rfl)
  refine ⟨lo,hi,hy,fr,hs.table hn a.table keep,hs.input hl a.roots fr,
    hs.result ho a.output fr,?_,?_,fun _ => a.number (by simp)⟩
  · intro v
    rw [wj _ (.inl (by have := hn.lt v; unfold j top bottom tags; omega))]
    exact a.marks v
  · change Frames key b q N ((x,R)::S)
    rw [Frames]
    refine ⟨(wj _ (.inl (by unfold j; omega))).trans hx,?_,
      frames_frame tail keep (wj.keep (.inl (by unfold j; omega)))⟩
    change Row N key b (tags b q) (N j) R
    rw [show N j = M (p+1) from Function.update_self ..]
    exact row_frame hr keep

def popped (M : Mem) (i x : ℕ) := Function.update (Function.update M i x) (i+1) x

theorem Live.pop (a : Live key A b q h r o ⟨u,n,L,(x,[])::S⟩ M)
    (hs : Space w q b h r o) (hn : Keys.Names key q)
    (hl : 2*L.length ≤ r) (ho : u.out.length+1 ≤ q) (ht : S.length+1 ≤ q) :
    let i := o-2*u.out.length-2
    let N := popped M i (key x)
    M (top b q S.length) = key x ∧ M (top b q S.length+1) = 0 ∧
    WritesIn M N (b+9*q) o ∧ Live key A b q h r o ⟨leave u x,n,L,S⟩ N := by
  intro i N
  obtain ⟨hx,hr,tail⟩ := (show Frames key b q M ((x,[])::S) from a.stack)
  have bound := hs.endSpace
  have sep := hs.sep
  have lo : b+9*q ≤ i := by unfold i; omega
  have fr : WritesIn M N i (i+2) := pair_frame M i _ _
  have keep := fr.keep (s := b) (t := tags b q) (.inl (by unfold tags; omega))
  refine ⟨hx,hr,fr.widen lo (by unfold i; omega),hs.table hn a.table keep,?_,?_,?_,
    frames_frame tail keep (fr.keep (.inl (by simp only [top,bottom]; omega))),
    fun _ => a.number (by simp)⟩
  · have inp : Block.HoldsList (r-2*L.length) (vector key L) M := a.roots
    apply inp.frame
    intro z l t
    rw [length_vector] at t
    apply fr
    left
    have := hs.roots
    unfold tags at *
    omega
  · change Block.HoldsList (o-2*(x::u.out).length) (vector key (x::u.out)) N
    rw [cons_vec,show o-2*(x::u.out).length = i by simp only [List.length_cons]; unfold i; omega,
      Block.holdsList_cons_iff,Block.holdsList_cons_iff,
      show i+1+1 = o-2*u.out.length by unfold i; omega]
    refine ⟨by simp [N,popped],by simp [N,popped],?_⟩
    exact a.output.frame fun z l _ => fr z (.inr (by dsimp at l; unfold i; omega))
  · intro v
    rw [fr _ (.inl (by have := hn.lt v; unfold tags; omega))]
    exact a.marks v

variable [DecidableEq V]

theorem Live.push (a : Live key A b q h r o c M)
    (hs : Space w q b h r o) (hn : Keys.Names key q) (x : V)
    (hl : c.roots.length ≤ q) (ho : c.work.out.length ≤ q)
    (ht : c.stack.length+1 ≤ q) (hp : 0 < c.next) :
    let i := top b q c.stack.length
    let N := pushed key b q h i c.next M x
    WritesIn M N (tags b q) (b+9*q) ∧
    Live key A b q h r o ⟨enter c.work (c.next-1) x,c.next,c.roots,(x,A x)::c.stack⟩ N := by
  intro i N
  have h1 : bottom b q ≤ i := Nat.le_add_right _ _
  have h2 : i+2 ≤ b+9*q := by unfold i top bottom; omega
  have fr := push_frame hn h1 h2 h c.next M x
  have keep := fr.keep (s := b) (t := tags b q) (.inl le_rfl)
  have hx := hn.lt x
  have left : tags b q+key x < bottom b q := by unfold bottom tags; omega
  have fw : Keep M N (bottom b q) i := by
    intro t l r
    unfold N pushed
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  refine ⟨fr,hs.table hn a.table keep,hs.input hl a.roots fr,
    hs.result ho a.output fr,?_,?_,fun _ => hp⟩
  · intro v
    have hv : tags b q+key v < bottom b q := by have := hn.lt v; unfold bottom tags; omega
    change N (tags b q+key v) = if (enter c.work (c.next-1) x).mark v then
      (enter c.work (c.next-1) x).tag v+1 else 0
    unfold N pushed
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    by_cases e : v = x
    · subst v; simp [enter,Nat.sub_add_cancel hp]
    rw [Function.update_of_ne (by have := hn.inj.ne e; omega)]
    simpa [enter,e] using a.marks v
  · change Frames key b q N ((x,A x)::c.stack)
    rw [Frames]
    refine ⟨?_,?_,frames_frame a.stack keep fw⟩
    · change N i = key x
      simp [N,pushed]
    · change Row N key b (tags b q) (N (i+1)) (A x)
      rw [show N (i+1) = M (h+key x) from Function.update_self ..]
      exact row_frame (a.table x) keep

end DFVS.Flat.SccStore
