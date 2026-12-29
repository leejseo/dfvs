import SccUpdate
import SccStep

/-! # Simulation of one DFS tick on the shared memory -/
namespace DFVS.Flat.SccStore
open Cslib.WordRAM RamScc SccStep
open Induce (Mem)
open Slots (WritesIn Words)

variable {V : Type} {key : V → ℕ} {A : V → List V} {M N : Mem}
  {b q h r o n i w t : ℕ} {L R : List V} {S : List (V × List V)}
  {x y : V} {u : Work V} {c : Config V}

def bank (b q h r o t : ℕ) (c : Config V) (M : Mem) : Bank :=
  ⟨M,t,h,tags b q,bottom b q,top b q c.stack.length,r-2*c.roots.length,r,
    o-2*c.work.out.length,c.next⟩

def Sim (w q b h r o t : ℕ) (key : V → ℕ) (A : V → List V)
    (M : Mem) (c d : Config V) : Prop :=
  ∃ N, Tick w (bank b q h r o (t+1) c M) (bank b q h r o t d N) ∧
    WritesIn M N (tags b q) o ∧ Live key A b q h r o d N

variable [DecidableEq V]

private theorem visit {d : Config V} (hs : Space w q b h r o) (hn : Keys.Names key q)
    (x : V) (hl : d.roots.length ≤ q) (ho : d.work.out.length ≤ q)
    (ht : d.stack.length+1 ≤ q) (hp : 0 < d.next)
    (fr : WritesIn M N (tags b q) (b+9*q)) (a : Live key A b q h r o d N)
    (seen : N (tags b q+key x) ≠ 0 → Fits w (tags b q+key x) →
      Tick w (bank b q h r o (t+1) c M) (bank b q h r o t d N))
    (fresh : N (tags b q+key x) = 0 → Fits w (tags b q+key x) →
      Fits w (h+key x) → Fits w (top b q d.stack.length+2) →
      Tick w (bank b q h r o (t+1) c M) ((bank b q h r o t d N).push (key x))) :
    Sim w q b h r o t key A M c (RamScc.test A x d) := by
  have hi := hs.endSpace
  have hx := hn.lt x
  have hhi := hs.hhi
  have hz := a.marks x
  have wl : Fits w (tags b q+key x) := hs.room.of_le (by unfold tags; omega)
  unfold RamScc.test
  split
  next e =>
    rw [if_pos e] at hz
    exact ⟨N,seen (by omega) wl,fr.widen le_rfl (by omega),a⟩
  next e =>
    rw [if_neg e] at hz
    obtain ⟨fr',a'⟩ := a.push hs hn x hl ho ht hp
    have go := fresh hz wl (hs.room.of_le (by unfold tags at hhi; omega))
      (hs.room.of_le (by unfold top bottom; omega))
    refine ⟨_,?_,(fr.trans fr').widen le_rfl (by omega),a'⟩
    have eq : top b q (d.stack.length+1) = top b q d.stack.length + 2 := by
      unfold top; omega
    simpa only [bank,Bank.push,pushed,enter,List.length_cons,eq] using go

private theorem rootCase (hs : Space w q b h r o) (hn : Keys.Names key q)
    (hf : Fits w (t+1)) (hl : 2*(x::L).length ≤ r) (hi : i+(x::L).length < q)
    (ho : u.out.length ≤ q) (a : Live key A b q h r o ⟨u,i,x::L,[]⟩ M) :
    Sim w q b h r o t key A M ⟨u,i,x::L,[]⟩ (RamScc.test A x ⟨u,i+1,L,[]⟩) := by
  obtain ⟨hx,hd⟩ := a.root hl
  let z := bank b q h r o (t+1) ⟨u,i,x::L,[]⟩ M
  have sep := hs.sep
  have e : z.root+2 = r-2*L.length := by
    simp only [z,bank,List.length_cons] at *; omega
  have ne : z.root ≠ z.endRoot := by
    simp only [z,bank,List.length_cons] at *; omega
  have eq : z.nextRoot = bank b q h r o t ⟨u,i+1,L,[]⟩ M := by
    unfold Bank.nextRoot
    rw [e]
    rfl
  have wr : Fits w (z.root+2) := hs.room.of_le (by rw [e]; omega)
  have wn : Fits w (z.num+1) := hs.room.of_le (by
    simp only [z,bank,List.length_cons] at *; omega)
  simp only [List.length_cons] at hi
  refine visit hs hn x (by dsimp; omega) ho (by dsimp; omega) (Nat.succ_pos _)
    (fun _ _ => rfl) hd ?_ ?_
  · intro hm wl
    rw [← eq]
    exact rootSeen (b := z) (Nat.succ_ne_zero _) hf rfl ne hx wr wn hm wl
  · intro hm wl wh ws
    rw [← eq]
    exact rootFresh (b := z) (Nat.succ_ne_zero _) hf rfl ne hx wr wn hm wl wh ws

private theorem arcCase (hs : Space w q b h r o) (hn : Keys.Names key q)
    (hf : Fits w (t+1)) (hl : L.length ≤ q) (ho : u.out.length ≤ q)
    (ht : S.length+1 < q) (a : Live key A b q h r o ⟨u,i,L,(x,y::R)::S⟩ M) :
    Sim w q b h r o t key A M ⟨u,i,L,(x,y::R)::S⟩ (RamScc.test A y ⟨u,i,L,(x,R)::S⟩) := by
  obtain ⟨lo,hi,hy,fr,hd⟩ := a.arc hs hn hl ho ht.le
  let z := bank b q h r o (t+1) ⟨u,i,L,(x,y::R)::S⟩ M
  let p := M (top b q S.length+1)
  have pos := hs.pos
  have bound := hs.endSpace
  have e : z.sp = top b q S.length + 2 := by
    simp only [z,bank,List.length_cons,top]; omega
  have ne : z.sp ≠ z.stack := by rw [e]; change top b q _ + 2 ≠ bottom b q; unfold top; omega
  have hp : z.mem (z.sp-1) = p := by rw [e]; rfl
  have hne : p ≠ 0 := by unfold p; omega
  have ws : Fits w z.sp := hs.room.of_le (by rw [e]; unfold top bottom; omega)
  have wp : Fits w (p+1) := hs.room.of_le (by unfold tags at hi; unfold p; omega)
  have eq : z.nextArc p = bank b q h r o t ⟨u,i,L,(x,R)::S⟩
      (Function.update M (top b q S.length+1) (M (p+1))) := by
    unfold Bank.nextArc
    rw [e]
    rfl
  refine visit hs hn y hl ho (by dsimp; omega) (a.number (by simp)) fr hd ?_ ?_
  · intro hm wl
    rw [← eq]
    exact arcSeen (b := z) (Nat.succ_ne_zero _) hf ne hp hne hy ws wp
      (by rw [eq]; exact hm) wl
  · intro hm wl wh ww
    rw [← eq]
    exact arcFresh (b := z) (Nat.succ_ne_zero _) hf ne hp hne hy ws wp
      (by rw [eq]; exact hm) wl wh ww

omit [DecidableEq V] in
private theorem popCase (hs : Space w q b h r o) (hn : Keys.Names key q)
    (hf : Fits w (t+1)) (hl : 2*L.length ≤ r) (ho : u.out.length+1 ≤ q)
    (ht : S.length+1 ≤ q) (a : Live key A b q h r o ⟨u,i,L,(x,[])::S⟩ M) :
    Sim w q b h r o t key A M ⟨u,i,L,(x,[])::S⟩ ⟨leave u x,i,L,S⟩ := by
  obtain ⟨hx,ptr,fr,hd⟩ := a.pop hs hn hl ho ht
  let z := bank b q h r o (t+1) ⟨u,i,L,(x,[])::S⟩ M
  have bound := hs.endSpace
  have e : z.sp = top b q S.length + 2 := by
    simp only [z,bank,List.length_cons,top]; omega
  have ne : z.sp ≠ z.stack := by rw [e]; change top b q _ + 2 ≠ bottom b q; unfold top; omega
  have hp : z.mem (z.sp-1) = 0 := by rw [e]; exact ptr
  have go := SccStep.pop (b := z) (Nat.succ_ne_zero _) hf ne hp
    (hs.room.of_le (by rw [e]; unfold top bottom; omega)) (hs.room.of_le (Nat.sub_le _ _))
    (hs.room.of_le (by omega))
  have eq : z.pop = bank b q h r o t ⟨leave u x,i,L,S⟩
      (popped M (o-2*u.out.length-2) (key x)) := by
    unfold Bank.pop
    rw [e,Nat.add_sub_cancel,show z.mem (top b q S.length) = key x from hx]
    simp only [z,Bank.dec,bank,RamScc.leave,List.length_cons,popped,
      show o-2*(u.out.length+1) = o-2*u.out.length-2 by omega]
    rfl
  rw [eq] at go
  exact ⟨_,go,fr.widen (by unfold tags; omega) le_rfl,hd⟩

theorem simulate [Fintype V] (hs : Space w q b h r o) (hn : Keys.Names key q)
    (hf : Fits w (t+1)) (hq : n < q) (he : 2*n ≤ r) (hc : Fintype.card V = n)
    (hb : RamScc.Bounded n c) (a : Live key A b q h r o c M) :
    Sim w q b h r o t key A M c (RamScc.step A c) := by
  have hl := hb.counter
  have ht : c.stack.length + c.work.out.length ≤ n :=
    hb.cells.trans_le ((Finset.card_le_univ _).trans hc.le)
  rcases c with ⟨u,i,L,S⟩
  dsimp only at hl ht
  cases S with
  | nil =>
    cases L with
    | nil =>
      exact ⟨M,SccStep.idle (b := bank b q h r o (t+1) ⟨u,i,[],[]⟩ M)
        (Nat.succ_ne_zero _) hf rfl rfl,fun _ _ => rfl,a⟩
    | cons x L =>
      exact rootCase hs hn hf (by omega) (by omega) (by omega) a
  | cons v S =>
    rcases v with ⟨x,R⟩
    rw [List.length_cons] at ht
    cases R with
    | nil => exact popCase hs hn hf (by omega) (by omega) (by omega) a
    | cons y R => exact arcCase hs hn hf (by omega) (by omega) (by omega) a

end DFVS.Flat.SccStore
