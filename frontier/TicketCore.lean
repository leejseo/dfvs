import ProfileCopy

/-! # A single instruction stream for both mixed counters

The row program is spliced between the outer visit and the inner
counter. There is one remaining worker position, the actual reset
of the inner digit cursor.
-/
namespace DFVS.Flat.TicketCore
open Cslib.WordRAM
open Relocate
open Induce (Mem)
open TicketLoop (cells data top)

abbrev R := (7+7+76)+7

def headIdx (i : Fin 7) : Fin R :=
  Fin.castAdd 7 (Fin.castAdd 76 (Fin.castAdd 7 i))

def outer : Code R := Mixed.program.mapIdx fun i f =>
  if i = 0 then .jump 15 else instr headIdx 0 (fun i => .halt (headIdx i)) f

def back : Code R := [.op (.copy (headIdx 5) (headIdx 3)),.jump 1]

-- The static registers are h, b, maximum base, digit base,
-- width base, deletion base and distance between the two rows.
def saved (h b i : ℕ) : Reg 7 :=
  ![h,b,i+4,data i h,top i h,top i h+h,cells h]

def parserArgs (i : Fin 76) : Arg 14 :=
  match i.val with
  | 1 | 8 | 10 => .lit 1
  | 2 => .lit 2
  | 3 | 16 => .reg 7
  | 4 => .reg 8
  | 5 => .reg 2
  | 6 | 18 => .reg 12
  | 7 | 17 => .reg 11
  | 19 | 68 => .reg 9
  | 69 => .reg 10
  | _ => .lit 0

def enter : Code R := (setup parserArgs).map (instr (Fin.castAdd 7) 15 (fun i => .halt (Fin.castAdd 7 i)))

def profileIdx (i : Fin 76) : Fin R := Fin.castAdd 7 (Fin.natAdd 14 i)
def leave (i : Fin 76) : Cmd R := if i = 74 then .jump 519 else .jump 13

def profile : Code R := ProfileCopy.program.map (instr profileIdx 91 leave)

def counterArgs : Fin 7 → Arg 90 :=
  ![.lit 0,.lit 1,.reg 10,.reg 88,.reg 13,.reg 10,.lit 0]

def beginInner : Code R := setup counterArgs

def worker := 526

def inner (active : Bool) : Code R := Mixed.program.mapIdx fun i f =>
  if i = 0 ∧ active = false then .halt 0
  else instr (Fin.natAdd 90) worker (fun _ => .jump 13) f

def code (active : Bool) : Code R :=
  outer ++ (back ++ (enter ++ (profile ++ (beginInner ++ inner active))))

def program := code true
def quiet := code false

@[simp] theorem outer_length : outer.length = 13 := by rw [outer,List.length_mapIdx,Mixed.fixed.1]
@[simp] theorem back_length : back.length = 2 := rfl
@[simp] theorem enter_length : enter.length = 76 := by rw [enter,List.length_map,len]
@[simp] theorem profile_length : profile.length = 428 := by
  rw [profile,List.length_map,ProfileCopy.length]
@[simp] theorem begin_length : beginInner.length = 7 := len _
@[simp] theorem inner_length (a : Bool) : (inner a).length = 13 := by
  rw [inner,List.length_mapIdx,Mixed.fixed.1]

theorem length : program.length = 539 := by simp [program,code]

theorem blocks (a : Bool) :
    At (code a) 0 outer ∧ At (code a) 13 back ∧ At (code a) 15 enter ∧
    At (code a) 91 profile ∧ At (code a) 519 beginInner ∧ At (code a) worker (inner a) := by
  have head : At (code a) 0 (outer ++ (back ++ (enter ++ (profile ++ (beginInner ++ inner a))))) :=
    At.self _
  have h₁ := head.suffix
  rw [outer_length] at h₁
  have h₂ := h₁.suffix
  rw [back_length] at h₂
  have h₃ := h₂.suffix
  rw [enter_length] at h₃
  have h₄ := h₃.suffix
  rw [profile_length] at h₄
  have h₅ := h₄.suffix
  rw [begin_length] at h₅
  exact ⟨head.prefix,h₁.prefix,h₂.prefix,h₃.prefix,h₄.prefix,h₅⟩

theorem atInner (a : Bool) : At (code a) worker (inner a) := (blocks a).2.2.2.2.2

theorem apart (j : ℕ) (ne : j ≠ worker) : quiet[j]? = program[j]? := by
  have aux (A : Code R) {U V : Code R} {i : ℕ} (hd : U[i-A.length]? = V[i-A.length]?) :
      (A++U)[i]? = (A++V)[i]? := by
    by_cases h : i < A.length
    · rw [List.getElem?_append_left h,List.getElem?_append_left h]
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),hd]
  unfold quiet program code
  by_cases h : j < worker
  · rw [← List.append_assoc,← List.append_assoc,← List.append_assoc,← List.append_assoc,
      ← List.append_assoc,← List.append_assoc,← List.append_assoc,← List.append_assoc]
    have he : ((((outer++back)++enter)++profile)++beginInner).length = worker := by
      simp [worker]
    rw [List.getElem?_append_left (l₂ := inner false) (by rwa [he]),
      List.getElem?_append_left (l₂ := inner true) (by rwa [he])]
  apply aux; apply aux; apply aux; apply aux; apply aux
  rw [inner,inner,List.getElem?_mapIdx,List.getElem?_mapIdx]
  have nd : j-outer.length-back.length-enter.length-profile.length-beginInner.length ≠ 0 := by
    simp only [outer_length,back_length,enter_length,profile_length,begin_length]
    unfold worker at h ne
    omega
  simp only [outer_length,back_length,enter_length,profile_length,begin_length] at nd
  simp [nd]

theorem closed {w : ℕ} {s t : State R} (go : Next w quiet s t) :
    s.pc ≠ worker ∧ Next w program s t := by
  have ne : s.pc ≠ worker := by
    intro e
    have hg : quiet[s.pc]? = some (.halt 0) := by
      rw [e]
      exact atInner false 0 _ rfl
    unfold Next at go
    rw [step_halt hg] at go
    contradiction
  unfold Next step at go
  rw [apart _ ne] at go
  exact ⟨ne,go⟩

end DFVS.Flat.TicketCore
