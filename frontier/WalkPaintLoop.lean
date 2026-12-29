import WalkPaintRead

/-! # Feeding a complete vector of colors -/
namespace DFVS.Flat.WalkISA.PaintLoop
open Cslib.WordRAM
open Link (Arg Segment)
open TicketPatch (R localWidth joint)
open Induce (Mem)
open Indexed (Mask)
open Slots (width Words)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W X : Mask V} {q K h b c : ℕ}
  {M N T D : Mem} {y z : Data R} {G : Segment R}

variable {p : Profile h b} {u : p.Ticket} {x : Data R} {n m : ℕ}

variable {s r i j a : ℕ} {f : Fin s → Fin r}

def body := (Segment.assignments fetch).seq (dispatch .label)
def done : Cond R := .eq 292 294
def loop := Segment.repeatUntil done body

theorem loop_good : loop.Good :=
  Segment.Good.repeatUntil _ ((Segment.assignments_good _).seq (dispatch_good _))

theorem iteration (v : Live q K T M D d p u y) (l : Labels q K f y)
    (idx : y.regs 292 = j) (lt : j < s) (act : Acts q h b d M N (command f ⟨j,lt⟩) n) :
    ∃ z t, body.Rounds done (localWidth q K+2) y z t ∧ t ≤ 117+2*n ∧
      Live q K T N D d p u z ∧ Keep y z ∧ z.regs 292 = j+1 := by
  have test : ¬done.Holds y := by change y.regs 292 ≠ y.regs 294; rw [idx,l.size]; omega
  obtain ⟨x,r,a,k,e,spec⟩ := read v l idx lt
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) v.frame.hv
  have h₁ : Fits (localWidth q K) j :=
    ((NetMasks.room hq).mono (fits q K)).of_le ((lt.le.trans l.small).trans (by omega))
  have h₂ : Fits (localWidth q K) (f ⟨j,lt⟩).val := l.bits.of_le (Fin.isLt _).le
  obtain ⟨z,t,g,b,w,h⟩ := a.dispatch spec ⟨h₁,h₂,Nat.two_pow_pos _,Nat.two_pow_pos _⟩ act
  refine ⟨z,_,.step test (r.seq g),by omega,w,k.trans ?_,(h 292 (.inr (by decide))).trans e⟩
  intro i hi
  exact h i (by unfold kept; omega)
theorem rounds (v : Live q K T M D d p u y) (l : Labels q K f y) (idx : y.regs 292 = 0)
    (le : j ≤ s) (steps : Steps q h b d M N (colors f j) n) :
    ∃ z t, body.Rounds done (localWidth q K+2) y z t ∧ t ≤ 117*j+2*n ∧
      Live q K T N D d p u z ∧ Keep y z ∧ z.regs 292 = j := by
  induction j generalizing N n with
  | zero =>
    obtain ⟨rfl,rfl⟩ := steps.empty
    exact ⟨y,0,.nil _,le_rfl,v,fun _ _ => rfl,idx⟩
  | succ j ih =>
    have eq : colors f (j+1) = colors f j ++ [command f ⟨j,le⟩] := by
      simp [colors,List.range_succ,show j < s from le,command]
    rw [eq] at steps
    obtain ⟨P,n₁,n₂,bef,last,rfl⟩ := steps.parts
    obtain ⟨x,m,r,b,w,k,e⟩ := ih (by omega) bef
    obtain ⟨z,t,g,a,o,d,c⟩ := iteration w (l.move k v w) e le last.single
    exact ⟨z,_,r.trans g,by omega,o,k.trans d,c⟩

end DFVS.Flat.WalkISA.PaintLoop
