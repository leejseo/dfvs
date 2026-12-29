import ProfileAnchor

/-! # The offset loop and its exact tie rule -/
namespace DFVS.Flat.ProfileScore
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words)
open RamTicket (wordBits tower_fits score best prepare layout height_spec periodAt_val
  periodAt_time towerAt_time anchorAt span)
open private best_offset from DFVS.RamTicketScalar

variable {w h b j z n : ℕ} {M : Mem} {p : Profile h b}

def winners (p : Profile h b) (n : ℕ) :=
  (best (score p.H (levels p.H) p.w) n).val

theorem first (p : Profile h b) : winners p 0 = (0,anchorCost p.H p.w 0) := by
  simp [winners,best]

theorem later (p : Profile h b) (n : ℕ) :
    winners p (n+1) = if anchorCost p.H p.w (n+1) < (winners p n).2
      then (n+1,anchorCost p.H p.w (n+1)) else winners p n := by
  simp [winners,best]
  rfl

def rate (H : ℕ) := 14+levels H*(12+9*H)
def cost (H : ℕ) := offsetCount H * rate H

structure Saved (M : Mem) (j : ℕ) (p : Profile h b) (n : ℕ) (y : Bank) : Prop where
  mem : y.mem = M
  base : y.base = j
  H : y.H = p.H
  r : y.r = n
  prev : y.prev = offsetCount p.H
  index : y.i = levels p.H
  best : (y.win,y.low) = winners p n

theorem offsets (hw : wordBits h b ≤ w) (hb : Fits w (j+p.H))
    (rows : ProfileParse.Rows M j z p) (hn : n < offsetCount p.H) :
    ∃ y t, Saved M j p n y ∧ t+3 ≤ (n+1)*rate p.H ∧
      Run w 0 (entry M j p.H) 31 y t := by
  induction n with
  | zero =>
    obtain ⟨y,t,e,le,go⟩ := candidate (entry M j p.H) hw hb rows rfl
    have stop := firstScore (w := w) y e.r
    refine ⟨{y with win := y.r,low := y.total},t+3,⟨e.mem,e.base,e.H,e.r,e.back,e.index,?_⟩,
      ?_,go.trans stop⟩
    · rw [first]
      exact Prod.ext e.r e.sum
    rw [zero_add,one_mul,rate]
    omega
  | succ n ih =>
    obtain ⟨y,t,e,le,go⟩ := ih (by omega)
    have hf : Fits w (offsetCount p.H) :=
      Fits.mono (tower_fits p (Nat.sub_le (levels p.H) 1)).2 hw
    have adv := advance y (hf.of_le (by rw [e.r]; omega)) (by rw [e.r,e.prev]; omega)
    let x := {y with r := y.r+1}
    have rows' : ProfileParse.Rows x.mem x.base z p := by
      change ProfileParse.Rows y.mem y.base z p
      rw [e.mem,e.base]
      exact rows
    obtain ⟨a,k,u,lk,scan⟩ := candidate x hw (by change Fits w (y.base+p.H); rw [e.base]; exact hb)
      rows' e.H
    have tr := (go.trans adv).trans scan
    have er : a.r = n+1 := u.r.trans (congrArg Nat.succ e.r)
    have es : a.total = anchorCost p.H p.w (n+1) := by
      change a.total = partialCost p (n+1) (levels p.H)
      rw [u.sum,← er,u.r]
    have ew : (a.win,a.low) = winners p n := (Prod.ext u.win u.low).trans e.best
    have el : a.low = (winners p n).2 := congrArg Prod.snd ew
    have cmp : a.total < a.low ↔ anchorCost p.H p.w (n+1) < (winners p n).2 := by rw [es,el]
    rw [Nat.succ_mul (n+1)]
    have bd : t+3+k+4+3 ≤ (n+1)*rate p.H+rate p.H := by
      have r := rate.eq_def p.H
      omega
    by_cases c : a.total < a.low
    · refine ⟨{a with win := a.r, low := a.total},t+3+k+4,
        ⟨u.mem.trans e.mem,u.base.trans e.base,u.H,er,u.back,u.index,?_⟩,bd,
        tr.trans (lowerScore a (by rw [er]; omega) c)⟩
      rw [later,if_pos (cmp.mp c)]
      exact Prod.ext er es
    refine ⟨a,t+3+k+3,⟨u.mem.trans e.mem,u.base.trans e.base,u.H,er,u.back,u.index,?_⟩,
      by omega,tr.trans (keepScore a (by rw [er]; omega) c)⟩
    rw [later,if_neg (mt cmp.mpr c)]
    exact ew

structure Selected (w j : ℕ) (M : Mem) (p : Profile h b) : Prop where
  initial : (entry M j p.H).data.Bounded w
  trace : ∃ y t, y.mem = M ∧ y.i = (prepare p).val.L ∧ y.win = (prepare p).val.r ∧
    y.r = offsetCount p.H ∧ t+1 ≤ cost p.H ∧ Run w 0 (entry M j p.H) 34 y t ∧
    step w program (y.atPC 34) = .halt (prepare p).val.r

theorem execute (hw : wordBits h b ≤ w) (hm : Words w M) (hb : Fits w (j+p.H))
    (rows : ProfileParse.Rows M j z p) : Selected w j M p := by
  have init : (entry M j p.H).data.Bounded w := by
    refine ⟨?_,hm⟩
    intro a
    fin_cases a <;> first
      | exact hb.of_le (Nat.le_add_right j p.H)
      | exact hb.of_le (Nat.le_add_left p.H j)
      | apply RadixStep.small hw; simp [entry,Bank.data]
  have hp := offsetCount_pos p.H
  have he : offsetCount p.H-1+1 = offsetCount p.H := by omega
  obtain ⟨y,t,e,le,go⟩ := offsets hw hb rows (n := offsetCount p.H-1) (by omega)
  have hr : y.r+1 = offsetCount p.H := by rw [e.r,he]
  have hf : Fits w (offsetCount p.H) :=
    Fits.mono (tower_fits p (Nat.sub_le (levels p.H) 1)).2 hw
  have endrun := finish y (hr.symm ▸ hf) (hr.trans e.prev.symm)
  have win : y.win = (prepare p).val.r :=
    (congrArg Prod.fst e.best).trans ((best_offset _ _).trans (prepare p).val.offset_eq.symm)
  rw [he] at le
  refine ⟨init,{y with r := y.r+1},t+2,e.mem,e.index.trans (prepare p).val.levels_eq.symm,
    win,hr,le,go.trans endrun,?_⟩
  rw [step_halt (i := 5) rfl]
  exact congrArg Outcome.halt win

theorem Selected.halt (tr : Selected w j M p) :
    ∃ t ≤ cost p.H, run w program (cost p.H) ((entry M j p.H).atPC 0) =
      some ((prepare p).val.r,t) := by
  obtain ⟨y,t,_,_,_,_,ht,go,done⟩ := tr.trace
  exact ⟨t+1,ht,run_mono (Executes.of_runs go (Executes.halt done)).run_eq ht⟩

open Indexed (Code)
theorem scan_time (f : ℕ → ℕ) (H : ℕ) :
    (span (fun j => .ret (f j)) 1 H).time = 4*H+1 := by
  induction H with
  | zero => rfl
  | succ H ih =>
    rw [span,Code.time_bind,Code.time_bind,Code.time_pure,Code.time_ret,ih]
    omega

theorem score_time (H L : ℕ) (f : ℕ → ℕ) (r : ℕ) :
    L*(4*H+12)+1 ≤ (score H L f r).time := by
  unfold score
  induction L with
  | zero => simp [span]
  | succ L ih =>
    rw [Nat.succ_mul,span,Code.time_bind]
    simp only [anchorAt] at ih
    simp only [Code.time_bind,Code.time_pure,towerAt_time,anchorAt,periodAt_time,scan_time]
    omega

theorem best_time (H : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (k+1)*rate H ≤ 5*(best (score H (levels H) f) k).time := by
  induction k with
  | zero =>
    rw [best,Code.time_bind,Code.time_pure,zero_add,one_mul,rate]
    have := score_time H (levels H) f 0
    simp only [mul_add,mul_left_comm (levels H) 4 H,mul_left_comm (levels H) 9 H] at *
    omega
  | succ k ih =>
    rw [best,Code.time_bind,Code.time_bind,Code.time_pure,Nat.succ_mul (k+1)]
    have : rate H ≤ 5*((score H (levels H) f (k+1)).time + 3) := by
      have := score_time H (levels H) f (k+1)
      unfold rate
      simp only [mul_add,mul_left_comm (levels H) 4 H,mul_left_comm (levels H) 9 H] at *
      omega
    omega

theorem cost_le (p : Profile h b) : cost p.H ≤ 5*(prepare p).time := by
  have hp := offsetCount_pos p.H
  have hs := best_time p.H p.w (offsetCount p.H-1)
  rw [show offsetCount p.H-1+1 = offsetCount p.H by omega] at hs
  simp only [cost,prepare,Code.time_bind,RamTicket.time_attach,Code.time_pure,layout,
    (height_spec _).1,periodAt_val,← offsetCount.eq_def]
  omega

end DFVS.Flat.ProfileScore
