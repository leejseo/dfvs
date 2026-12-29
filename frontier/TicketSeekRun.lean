import TicketSeekRow

/-! # A bounded run through the levels preceding the requested split -/
namespace DFVS.Flat.TicketQuery.Seek
open Cslib.WordRAM Finset
open TicketPatch (R)

variable {h b w i a k : ℕ} {p : Profile h b} {u : p.Ticket} {y : Data R}

def entry (p : Profile h b) (y : Data R) : Reg :=
  ⟨0,1,firstPlan p (y.regs 67),0,0,0,0,0,0⟩

def start (p : Profile h b) (y : Data R) (i a : ℕ) :=
  (entry p y).atPC (cache p y i a) y.mem 0

theorem preceding (f : Resident p u w y) (hi : i < levels p.H)
    (ha : a ∈ starts p.H p.r (i+1)) (hk : k ≤ i) :
    ∃ (x : Reg) (t : ℕ), Runs w program (start p y i a) (x.atPC (cache p y i a) y.mem 0) t ∧
      x.k = k ∧ x.t = tower k ∧ x.ptr = firstPlan p (y.regs 67) + levelWords p k ∧
      t ≤ 16*k + 13*(∑ j ∈ range k, p.count j) := by
  induction k with
  | zero =>
    refine ⟨entry p y,0,.refl _,rfl,rfl,?_,Nat.zero_le _⟩
    simp [entry,levelWords]
  | succ k ih =>
    let c := cache p y i a
    obtain ⟨x,t,r,xk,xt,ptr,le⟩ := ih (by omega)
    let z := {x with m := c.H}
    have st := whole (w:=w) c y.mem x (by change x.k ≠ i;omega)
    have pos : 1 ≤ z.m := (mem_starts.mp ha).1.trans (mem_starts.mp ha).2.1
    have zt : z.t = tower z.k := xt.trans (congrArg tower xk.symm)
    have kz : z.k = k := xk
    have nxt : z.ptr+rowWords p z.k z.m = firstPlan p (y.regs 67)+levelWords p (k+1) := by
      change x.ptr+rowWords p x.k p.H = _
      rw [ptr,xk,levelWords,levelWords,sum_range_succ,add_assoc]
    have ok : Fits w (z.ptr+rowWords p z.k z.m) := by
      rw [nxt]
      exact (f.plan (hk.trans_lt hi)).addr
    obtain ⟨v,n,go,vk,vt,vp,bound⟩ := row f.toRecord z (by omega) zt ⟨le_rfl,.inl rfl⟩ pos ok i a
    have back := nextLevel (w := w) c y.mem v (by change v.k ≠ i;omega)
      (f.input.level.of_le (show v.k+1 ≤ levels p.H by omega))
    refine ⟨_,_,((r.trans st).trans go).trans back,?_,?_,vp.trans nxt,?_⟩
    · exact congrArg (·+1) (vk.trans kz)
    · exact vt.trans (congrArg (fun j => tower (j+1)) kz)
    rw [sum_range_succ]
    rw [kz] at bound
    omega

theorem read (f : Resident p u w y) (hi : i < levels p.H)
    (ha : a ∈ starts p.H p.r (i+1)) :
    ∃ (z : Reg) (t : ℕ), Runs w program (start p y i a) (z.atPC (cache p y i a) y.mem 31) t ∧
      z.ptr = splitAddr p (y.regs 67) i a ∧ t ≤ 42*h+13 := by
  let c := cache p y i a
  obtain ⟨x,t,r,xk,xt,ptr,le⟩ := preceding f hi ha (le_refl i)
  let z := {x with m := c.last}
  have st := part (w:=w) c y.mem x xk
  have lev := hi.trans_le (RamTicket.level_bound p)
  have bound : (∑ j ∈ range i, p.count j) + p.count i ≤ 2*h := by
    rw [← sum_range_succ]
    exact (sum_le_sum_of_subset (range_mono hi)).trans (accumulated p)
  have kz : z.k = i := xk
  have mz : z.m = a-1 := rfl
  have ep : z.ptr+rowWords p z.k z.m = splitAddr p (y.regs 67) i a := by
    rw [kz,mz]
    exact congrArg (·+rowWords p i (a-1)) ptr
  by_cases m0 : z.m = 0
  · have endPtr : z.ptr = splitAddr p (y.regs 67) i a := by
      rw [m0,zero,add_zero] at ep
      exact ep
    exact ⟨z,_,(r.trans st).trans (none c y.mem z m0),endPtr,by omega⟩
  have ⟨lo,up,_⟩ := mem_starts.mp ha
  have hc : Closed p z.k z.m := by
    rw [kz,mz]
    exact ⟨by omega,.inr (by rwa [Nat.sub_add_cancel lo])⟩
  have ok : Fits w (z.ptr+rowWords p z.k z.m) := by rw [ep];exact (f.split hi ha).addr
  obtain ⟨v,n,go,vk,_,vp,lim⟩ := row f.toRecord z (by omega) (xt.trans (congrArg tower kz.symm))
    hc (by omega) ok i a
  rw [kz] at lim
  exact ⟨v,_,((r.trans st).trans go).trans (finish c y.mem v (vk.trans kz)),vp.trans ep,by omega⟩

end DFVS.Flat.TicketQuery.Seek
