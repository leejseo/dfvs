import TicketQueryCore

/-! # Source traces for the two hierarchy queries -/
namespace DFVS.Flat.TicketQuery
open Cslib.WordRAM RowControl
open Induce (Mem)

variable {h b i a j n : ℕ} {g : Input h b} {M : Mem} {span : Bool}

def both (g : Input h b) (j i : ℕ) := {main g j i with
  i := i+1, t := tower (i+1), v := period (i+1), rv := g.p.r%period (i+1)}

theorem extra (hi : i < levels g.p.H) (M : Mem) (j : ℕ) :
    Runs g.w (code true) (At g M i 74 (main g j i)) (At g M i 38 (both g j i)) 5 := by
  let x := main g j i
  let y := {x with i := i+1}
  let z := {y with t := tower (i+1)}
  let u := {z with v := period (i+1)}
  have step1 : Next g.w (code true) (At g M i 74 x) (At g M i 75 y) := by
    refine step_op (s := At g M i 74 x) (o := .bin .add 7 7 1) rfl ?_
    change (x.data g.cache M i).put g.w 7 (i+1) = _
    rw [Data.put_of_fits (g.level.of_le hi),set_i]
  have step2 : Next g.w (code true) (At g M i 75 y) (At g M i 76 z) := by
    refine step_op (s := At g M i 75 y) (o := .bin .shiftLeft 8 1 8) rfl ?_
    change (y.data g.cache M i).put g.w 8 (1 <<< tower i) = _
    rw [shift,Data.put_of_fits (g.tower hi),set_t]
  have step3 : Next g.w (code true) (At g M i 76 z) (At g M i 77 u) := by
    refine step_op (s := At g M i 76 z) (o := .bin .mul 11 8 8) rfl ?_
    change (z.data g.cache M i).put g.w 11 (tower (i+1) * tower (i+1)) = _
    rw [square,Data.put_of_fits (g.period hi),set_v]
  have step4 : Next g.w (code true) (At g M i 77 u) (At g M i 78 (both g j i)) := by
    refine step_op (s := At g M i 77 u) (o := .bin .mod 12 6 11) rfl ?_
    change (u.data g.cache M i).put g.w 12 (g.p.r%period (i+1)) = _
    rw [Data.put_of_fits ((g.period hi).of_le (Nat.mod_lt _ (period_pos _)).le),set_rv]
    rfl
  exact .head _ _ _ _ step1 (.head _ _ _ _ step2 (.head _ _ _ _ step3
    (.head _ _ _ _ step4 (.single
      (step_jump (s := At g M i 78 (both g j i)) (t := 38) rfl)))))

def source (g : Input h b) (M : Mem) (i j : ℕ) := At g M i 68 (active j 0)

structure Answer (p : Profile h b) (M : Mem) (span : Bool) (i j : ℕ) (z : State 19) : Prop where
  mem : z.data.mem = M
  period_low : z.data.regs 9 = period i
  residue_low : z.data.regs 10 = p.r % period i
  value : z.data.regs 16 = if span then p.sizeAt i (j+1) else p.count i
  more : span = true → z.data.regs 11 = period (i+1) ∧ z.data.regs 12 = p.r % period (i+1) ∧
    z.data.regs 13 = stop p.H p.r (i+1) (j+1) ∧ z.data.regs 15 = p.budgetAt i (j+1)

def Result (g : Input h b) (M : Mem) (span : Bool) (i j : ℕ) :=
  ∃ z t, Runs g.w (code span) (source g M i j) z t ∧
    step g.w (code span) z = .halt (z.data.regs 16) ∧
    Answer g.p M span i j z ∧ t ≤ 4*i + 16*g.p.H + 13

theorem count (hi : i ≤ levels g.p.H) (rows : g.rows M) : Result g M false i 0 := by
  have start := arrive (span:=false) hi M 0
  have jump : Next g.w (code false) (At g M i 74 (main g 0 i)) (At g M i 8 (main g 0 i)) :=
    step_jump (s := At g M i 74 (main g 0 i)) (t := 8) rfl
  obtain ⟨a,go⟩ := countPrefix g (main g 0 i) (i := i) rfl rfl rfl rfl le_rfl
  let z := {main g 0 i with j := g.p.H,s := g.p.count i,tmp := a}
  have last : Path g 8 z 18 z [] 1 := .silent fun _ _ _ => maskEnd _ _ _ z rfl
  obtain ⟨t,le,walk⟩ := along (go.seq last) rfl rows i false
  refine ⟨At g M i 18 z,_,(start.trans (.single jump)).trans walk,
    step_halt (i := 16) rfl,⟨rfl,rfl,rfl,rfl,by simp⟩,?_⟩
  omega

theorem interval (hi : i < levels g.p.H) (ha : a ∈ starts g.p.H g.p.r (i+1))
    (rows : g.rows M) : Result g M true i (a-1) := by
  let x := both g (a-1) i
  have level : Level g.p i x := ⟨hi,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have start := (arrive (span := true) hi.le M (a-1)).trans (extra hi M _)
  obtain ⟨u,go⟩ := RowControl.interval (g := g) level ha rfl
  let z := state x a (stop g.p.H g.p.r (i+1) a) (g.p.budgetAt i a) (g.p.sizeAt i a) u
  have last : Path g 59 z (if z.a = 0 then 62 else 60) z [] 1 := by
    split
    next e => exact .silent fun _ _ _ => firstTest _ _ _ z e
    next e => exact .silent fun _ _ _ => optionTest _ _ _ z e
  obtain ⟨t,le,tr⟩ := along (go.seq last) rfl rows i true
  refine ⟨At g M i (if z.a = 0 then 62 else 60) z,_,start.trans tr,?_,?_,?_⟩
  · split <;> exact step_halt (i := 16) rfl
  · have he := Nat.sub_add_cancel (mem_starts.mp ha).1
    exact ⟨rfl,rfl,rfl,by rw [he]; rfl,fun _ => ⟨rfl,rfl,by rw [he]; rfl,by rw [he]; rfl⟩⟩
  have := (stop_bounds ha).2
  have := (mem_starts.mp ha).1
  omega

end DFVS.Flat.TicketQuery
