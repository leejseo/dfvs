import ComposeRAM
import FuseCharge

/-! # One program from the two live fields to the end of the maximum row

The parser, hierarchy loop and row writer share memory. Each stage
initializes its successor's registers with ordinary instructions.
An invalid field pair returns zero. A valid pair returns the exclusive
end of the row, which is positive even for an empty row.
-/
namespace DFVS.Flat.ProfileMachine
open Cslib.WordRAM
open Relocate
open Induce (Mem)
open Slots (Words)
open RamTicket (Outer parser)

def fields : Code 20 := widen FieldScan.program 4

def runScore (i : Fin 20) := decide (i = 1)

def scoreArgs : Fin 16 → Arg 20 :=
  ![.lit 0,.lit 1,.reg 17,.reg 13,.lit 0,.lit 0,.lit 0,.lit 0,
    .lit 0,.lit 0,.lit 0,.lit 0,.lit 0,.lit 0,.lit 0,.lit 0]

def first : Code 36 := chain fields ProfileScore.program runScore scoreArgs

def runRows (i : Fin 36) := decide (i = 25)

def rowArgs : Fin 32 → Arg 36 :=
  ![.lit 0,.lit 1,.reg 17,.reg 18,.reg 13,.reg 27,.reg 25,
    .lit 0,.lit 1,.lit 0,.lit 0,.lit 0,.lit 0,.lit 0,.lit 0,.reg 16,.lit 0,.lit 0,.reg 19,
    .lit 0,.lit 0,.lit 0,.lit 0,.lit 0,.lit 0,.lit 0,.lit 0,.lit 0,.lit 0,.lit 0,.lit 0,.lit 0]

def program : Code 68 := chain first FuseStep.program runRows rowArgs

theorem length : program.length = 415 := by
  rw [program,chain_length,first,chain_length,FuseStep.length,ProfileScore.fixed.1,
    fields,widen,List.length_map,FieldScan.fixed.1]

def fixed (h u v j : ℕ) : Reg 4 := ![h,u,v,j]

def start (M : Mem) (h b i j u v : ℕ) : State 68 :=
  add (add (add ((ProfileParse.entry M h b i u v).atPC 0) (fixed h u v j))
    (fun _ : Fin 16 => 0)) (fun _ : Fin 32 => 0)

variable {w h b i j u v t d : ℕ} {M N P : Mem}
  {p : Profile h b} {x : Outer h b} {r : Fin 16}

theorem bounded (tr : ProfileParse.Parsed w i u v M N x) (hj : Fits w j) :
    (start M h b i j u v).data.Bounded w := by
  apply Relocate.bounded _ _ (fun _ => fits_zero _)
  apply Relocate.bounded _ _ (fun _ => fits_zero _)
  apply Relocate.bounded (x := (ProfileParse.entry M h b i u v).atPC 0) tr.initial
  intro a
  fin_cases a
  · exact tr.initial.1 3
  · exact tr.initial.1 7
  · exact tr.initial.1 6
  exact hj

theorem exit_index (a : FieldScan.Bank) (endrun : step w FieldScan.program (a.atPC t) = .halt d) :
    (d = 0 ∧ FieldScan.program[t]? = some (.halt 0)) ∨
    (d = 1 ∧ FieldScan.program[t]? = some (.halt 1)) := by
  obtain ⟨r,pc,out⟩ := exit_code endrun
  have hr : r = 0 ∨ r = 1 := by
    have e := List.mem_of_getElem? pc
    simp [FieldScan.program] at e
    exact e
  rcases hr with rfl|rfl
  · exact .inl ⟨out.symm,pc⟩
  exact .inr ⟨out.symm,pc⟩

theorem reject (tr : ProfileParse.Parsed w i u v M N x) (j : ℕ) (bad : (parser x).val = none) :
    ∃ s t, Runs w program (start M h b i j u v) s t ∧ s.data.mem = N ∧
      step w program s = .halt 0 ∧ program[s.pc]? = some (.halt 0) ∧ t+1 ≤ ProfileParse.cost h b := by
  obtain ⟨a,l,t,mem,_,_,_,_,le,go,endrun⟩ := tr.trace
  rw [bad] at endrun
  have pc := ((exit_index a endrun).resolve_right (fun he => Nat.zero_ne_one he.1)).2
  let saved := fixed h u v j
  let z := fun _ : Fin 16 => 0
  let y := fun _ : Fin 32 => 0
  have parse : Runs w fields _ _ t := widen_run go saved
  have parseEnd : fields[(add (a.atPC l) saved).pc]? = some (.halt 0) :=
    widen_halt (P := FieldScan.program) (y := a.atPC l) pc saved
  have f := chain_prefix ProfileScore.program runScore scoreArgs parse z
  have fEnd : first[(add (add (a.atPC l) saved) z).pc]? = some (.halt 0) :=
    chain_dest ProfileScore.program runScore scoreArgs parseEnd z
  have g := chain_prefix FuseStep.program runRows rowArgs f y
  have gEnd : program[(add (add (add (a.atPC l) saved) z) y).pc]? = some (.halt 0) :=
    chain_dest FuseStep.program runRows rowArgs fEnd y
  exact ⟨_,t,g,mem,step_halt (i := 0) gEnd,gEnd,le⟩

def middle (h u v j : ℕ) (a : FieldScan.Bank) (l : ℕ) (s : ProfileScore.Bank) :=
  resume (add (a.atPC l) (fixed h u v j)) fields (s.atPC 34)

theorem scoreInput (h u v j l : ℕ) (a : FieldScan.Bank) (hc : a.count = p.H) :
    ∀ i, (scoreArgs i).read (add (a.atPC l) (fixed h u v j)).data.regs =
      (ProfileScore.entry N u p.H).data.regs i := by
  intro i
  fin_cases i <;> first | rfl | exact hc

theorem rowInput (j u v l : ℕ) (a : FieldScan.Bank) (s : ProfileScore.Bank)
    (hc : a.count = p.H) (hi : s.i = levels p.H) (hr : s.win = p.r) :
    ∀ i, (rowArgs i).read (middle h u v j a l s).data.regs =
      (FuseStep.start N h j u v p.H (levels p.H) p.r (fun _ => 0)).data.regs i := by
  intro i
  fin_cases i <;> first | rfl | exact hc | exact hi | exact hr

end DFVS.Flat.ProfileMachine
