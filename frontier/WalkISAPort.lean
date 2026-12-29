import WalkISAScrub

/-! # Register transfer from the live ticket header -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open TicketPatch (R localWidth base joint)
open Induce (Mem)

variable {V : Type} {d : Indexed.Data V} {q K h b n k w : ℕ}
  {M N T D : Mem} {y z x : Data R} {u : Job} {f g : Data 108}

def assign : List (Arg R) := [
  .copy 262 21,.copy 263 22,.copy 264 31,.copy 265 25,.const 266 2,.bin .mul 266 266 34,
  .copy 267 33,.copy 268 32,.const 273 0,.const 274 0,.const 275 0,.copy 276 34]

structure DataAt (u : Job) (y : Data R) : Prop where
  depth : y.regs 269 = u.depth
  size : y.regs 270 = u.size
  rank : y.regs 271 = u.rank
  arg : y.regs 272 = u.arg

structure Small (w : ℕ) (u : Job) : Prop where
  depth : Fits w u.depth
  size : Fits w u.size
  rank : Fits w u.rank
  arg : Fits w u.arg

def port (M : Mem) (y : Data R) : Data 108 :=
  ⟨fun i => (Arg.eval y assign).regs (registers.reg i),M⟩

theorem portAway (y : Data R) : Away y (Arg.eval y assign) := by
  intro i hi
  unfold kept at hi
  apply Arg.away
  simp [assign,Arg.dest,TicketPatch.R,Fin.ext_iff]
  omega

theorem portView (p : Frame q K h b T M D d y) :
    Link.View registers (localWidth q K) (2^width q) (port M y) (Arg.eval y assign) :=
  ⟨fun _ => rfl,p.ptr,fun _ e => by rw [Arg.mem,p.mem,localCell e]; rfl⟩

theorem enter (p : Frame q K h b T M D d y) (a : DataAt u y) :
    Input (port M y) d q h b u := by
  refine ⟨⟨p.qval,p.vs,p.es,p.exp,?_⟩,p.terminals,p.budget,a.depth,a.size,a.rank,a.arg,rfl⟩
  exact congrArg (2*·) p.ptr

theorem ctrl (q K : ℕ) : Fits (localWidth q K) (2*2^width q) := by
  unfold Fits
  rw [Nat.mul_comm 2,← pow_succ]
  exact Nat.pow_lt_pow_right (by decide) (by unfold localWidth; omega)

theorem clean_safe (p : Frame q K h b T M D d y) :
    Arg.Safe (localWidth q K+2) y assign := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) p.hv
  have k := ((NetMasks.room hq).mono (fits q K)).mono (show localWidth q K ≤ localWidth q K+2 by omega)
  simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,assign,Function.update,p.ptr]
  exact ⟨k.of_le (by omega),(ctrl q K).mono (by omega)⟩

theorem bounded (p : Frame q K h b T M D d y) (a : DataAt u y)
    (clean : ∀ i : Fin R, 168 ≤ i.val → i.val < 262 → y.regs i = 0)
    (small : Small (localWidth q K) u) : (port M y).Bounded (localWidth q K) := by
  refine ⟨?_,p.bound⟩
  intro i
  by_cases lo : i.val < 94
  · change Fits _ ((Arg.eval y assign).regs (registers.reg i))
    have hr : (registers.reg i).val = 168+i.val := rfl
    rw [Arg.away,clean _ (by omega) (by omega)]
    · exact Nat.two_pow_pos _
    simp [assign,Arg.dest,TicketPatch.R,Fin.ext_iff]
    omega
  have hq := lt_of_lt_of_le (Nat.succ_pos _) p.hv
  have e := enter p a
  have cap := ((NetMasks.room hq).mono (fits q K)).of_le (show q ≤ _ by omega)
  have expo : Fits (localWidth q K) (width q) :=
    lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right Nat.one_lt_two (by unfold localWidth; omega))
  have vs := p.hv
  unfold Indexed.Data.vol at vs
  rcases i with ⟨i,hi⟩
  change ¬i < 94 at lo
  have low : 94 ≤ i := by omega
  interval_cases i
  · change Fits (localWidth q K) ((port M y).regs 94)
    rw [e.volume]; exact cap
  · change Fits (localWidth q K) ((port M y).regs 95)
    rw [e.vertices]; exact cap.of_le (by omega)
  · change Fits (localWidth q K) ((port M y).regs 96)
    rw [e.arcs]; exact cap.of_le (by omega)
  · change Fits (localWidth q K) ((port M y).regs 97)
    rw [e.exponent]; exact expo
  · change Fits (localWidth q K) ((port M y).regs 98)
    rw [e.ctrl]; exact ctrl q K
  · change Fits (localWidth q K) ((port M y).regs 99)
    rw [e.terminals]; exact cap.of_le p.hq
  · change Fits (localWidth q K) ((port M y).regs 100)
    rw [e.budget]; exact cap.of_le p.bq
  · change Fits (localWidth q K) ((port M y).regs 101)
    rw [e.depth]; exact small.depth
  · change Fits (localWidth q K) ((port M y).regs 102)
    rw [e.size]; exact small.size
  · change Fits (localWidth q K) ((port M y).regs 103)
    rw [e.rank]; exact small.rank
  · change Fits (localWidth q K) ((port M y).regs 104)
    rw [e.arg]; exact small.arg
  · change Fits (localWidth q K) ((port M y).regs 105)
    exact (show Fits (localWidth q K) 0 from Nat.two_pow_pos _)
  · change Fits (localWidth q K) ((port M y).regs 106)
    exact (show Fits (localWidth q K) 0 from Nat.two_pow_pos _)
  · change Fits (localWidth q K) ((port M y).regs 107)
    exact (show Fits (localWidth q K) 0 from Nat.two_pow_pos _)

end DFVS.Flat.WalkISA
